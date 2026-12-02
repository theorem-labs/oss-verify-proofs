(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState DeflateGz GzHeader.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_fmts Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require MonadX.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import F_printf_iface.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD ZArmsGen BudLift BlkLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzLocaleP.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require LocalePresS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import kill_stmtS hput_siteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ArmBudS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import stage_consts_S stage_siteS_stmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PA_fr_lib PA_lib PA_model P_u16_u64 P_stage P_aflag.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import S_A10_lbl S_A10_walk.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require S_A10.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require ModelInv.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DP.Tr2.Sites Require LibRepDef_r2.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require H_hsetS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require SpinePure.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Sp Require A10_zlines.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Sp Require A_notecntL.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require keep_capS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require keep_siteOS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require Import LibRepCurDef_r2 LibRepDef2_r2 minvc_reframe_hS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require Import want_def_site_stmtOS deflate_push_siteOS keep_cur_defO_stmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require Import report_siteGPS note_siteGS note_msg_siteOS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Set Suggest Proof Using.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

 
Lemma S10_ENTRY_arm : S_DP_ENTRY = S_ARM_ENTRY 10.
Proof. vm_compute. reflexivity. Qed.
Lemma S10_EXIT_depi : S_DP_EXIT = S_DEPI.
Proof. vm_compute. reflexivity. Qed.

 
Lemma cs_mapC8_10 : forall l : list word, cells_size (map C8 l) = (8 * length l)%nat.
Proof. induction l as [|x l IH]; cbn [map cells_size csize]; [reflexivity|]. rewrite IH. cbn [length]. lia. Qed.

 
Lemma rw_cells_presS_keep10 : forall {rc : runConstT} F (Wn : Z -> Prop) m m' A cs,
  rw_cells psegsS m A cs -> presS F Wn m m' -> ac_sp F - S_DS_FRAME <= A -> A + Z.of_nat (cells_size cs) <= 2^64 ->
  (forall a, A <= a < A + Z.of_nat (cells_size cs) -> ~ Wn a) -> rw_cells psegsS m' A cs.
Proof.
  intros rc F Wn m m' A cs [[Hwf HB] HW0] PR LoA HiA NW. split; [split; [exact Hwf|]|].
  - destruct HB as (B0 & B1 & B2). split; [exact B0|]. split; [exact B1|]. intros i Hi.
    rewrite <- (B2 i Hi). unfold mrd. rewrite cells_bytes_length in Hi, B1 by exact Hwf.
    destruct (PR (A + Z.of_nat i) ltac:(lia) ltac:(left; split; [lia| apply NW; lia])) as [E _]. rewrite E. reflexivity.
  - destruct HW0 as (W0 & W1 & W2). split; [exact W0|]. split; [exact W1|]. intros i Hi.
    destruct (PR (A + i) ltac:(lia) ltac:(left; split; [lia| apply NW; lia])) as [_ X]. apply X. apply W2. exact Hi.
Qed.

 
Lemma presS_store10 : forall {rc : runConstT} F st (L : list block) m m' (W : Z -> Prop) l h,
  RHEAP st (ac_lb F ++ L) m -> sactx_ok F -> ac_sp F - S_DS_FRAME <= l ->
  munch [(l, h)] m m' -> wmono psegsS m m' -> (forall a, l <= a < h -> W a) ->
  presS F W m m'.
Proof.
  intros rc F st L m m' W l h HP AOK SPL MU WM HW a Ha HC.
  pose proof AOK as (A16 & ALO & ALS & AAB & AB47 & INB & PKC). pose proof (@ATOP_lo rc) as AL. unfold ARM_STACK_S in ALS.
  split; [| intros X; apply WM; exact X].
  apply MU. rewrite wa_unsigned by lia. cbn. split; [| exact I]. intros Hin.
  unfold pclientS, GLOBALS_TOP in HC. destruct HC as [[H1 H2]|[HC|[HC _]]].
  - exact (H2 (HW a Hin)).
  - destruct HC as (b & Hb & Hr).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact Hb)) as (Q1 & _ & _ & Q4 & _). lia.
  - lia.
Qed.

 
Lemma presS_store10g : forall {rc : runConstT} F st (L : list block) m0 m m' (W : Z -> Prop) l h,
  RHEAP st (ac_lb F ++ L) m0 -> sactx_ok F -> ac_sp F - S_DS_FRAME <= l ->
  munch [(l, h)] m m' -> wmono psegsS m m' -> (forall a, l <= a < h -> W a) ->
  presS F W m m'.
Proof.
  intros rc F st L m0 m m' W l h HP AOK SPL MU WM HW a Ha HC.
  pose proof AOK as (A16 & ALO & ALS & AAB & AB47 & INB & PKC). pose proof (@ATOP_lo rc) as AL. unfold ARM_STACK_S in ALS.
  split; [| intros X; apply WM; exact X].
  apply MU. rewrite wa_unsigned by lia. cbn. split; [| exact I]. intros Hin.
  unfold pclientS, GLOBALS_TOP in HC. destruct HC as [[H1 H2]|[HC|[HC _]]].
  - exact (H2 (HW a Hin)).
  - destruct HC as (b & Hb & Hr).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact Hb)) as (Q1 & _ & _ & Q4 & _). lia.
  - lia.
Qed.

 
Lemma presS_mono10 : forall {rc : runConstT} F (W W' : Z -> Prop) m m', (forall a, W a -> W' a) -> presS F W m m' -> presS F W' m m'.
Proof.
  intros rc F W W' m m' HW P a Ha HC. apply P; [exact Ha|].
  destruct HC as [[H1 H2]|HC]; [left; split; [exact H1| intros X; apply H2; apply HW; exact X]| right; exact HC].
Qed.

 
Lemma vat_cells10 : forall m vA v, VAT psegsS m vA v ->
  rw_cells psegsS m vA [C8 (Z_to_bv 64 (mv_prog v))] /\ rw_cells psegsS m (vA + 16) [C8 (Z_to_bv 64 (mv_pc v))] /\
  rw_cells psegsS m (vA + 32) [C8 (Z_to_bv 64 (mv_frame_end v))].
Proof.
  intros m vA v H. unfold VAT, vcells, vcells_lo in H. cbn [app] in H.
  pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) H) as [P0 H1]. cbn [cells_size csize Nat.add] in H1.
  pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) H1) as [_ H2]. cbn [cells_size csize Nat.add] in H2.
  pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) H2) as [P16 H3]. cbn [cells_size csize Nat.add] in H3.
  pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) H3) as [_ H4]. cbn [cells_size csize Nat.add] in H4.
  pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) H4) as [P32 _].
  replace (vA + Z.of_nat 8 + Z.of_nat 8) with (vA + 16) in P16 by lia.
  replace (vA + Z.of_nat 8 + Z.of_nat 8 + Z.of_nat 8 + Z.of_nat 8) with (vA + 32) in P32 by lia.
  split; [exact P0|]. split; [exact P16| exact P32].
Qed.
 
Lemma vat_set_pcS10 : forall m m' vA v x, VAT psegsS m vA v -> munch [(vA + 16, vA + 24)] m m' -> wmono psegsS m m' ->
  rw_cells psegsS m' (vA + 16) [C8 (Z_to_bv 64 x)] -> VAT psegsS m' vA (set_pc v x).
Proof.
  intros m m' vA v x H MU WM PC.
  unfold VAT, vcells, vcells_lo in *. cbn [app] in *.
  pose proof (proj1 (rw_cells_app psegsS _ _ [_; _] _) H) as [H01 Hr]. cbn [cells_size csize Nat.add] in Hr.
  pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) Hr) as [_ Hrest]. cbn [cells_size csize Nat.add] in Hrest.
  apply (proj2 (rw_cells_app psegsS _ _ [_; _] _)). split.
  - destruct v; cbn in *. eapply rw_cells_transport; [exact H01| exact MU| exact WM|]. cbn. lia.
  - cbn [cells_size csize Nat.add]. apply (proj2 (rw_cells_app psegsS _ _ [_] _)). split.
    + replace (vA + Z.of_nat 16) with (vA + 16) by lia. destruct v; exact PC.
    + cbn [cells_size csize Nat.add]. destruct v; cbn in *.
      eapply rw_cells_transport; [exact Hrest| exact MU| exact WM|]. cbn. lia.
Qed.
 
Lemma rw_cells_C8_eqS10 : forall m A (x y : word), rw_cells psegsS m A [C8 x] -> rw_cells psegsS m A [C8 y] -> x = y.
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
Lemma rw_cells_C8_lit_eqS10 : forall m A x y, rw_cells psegsS m A [C8 (Z_to_bv 64 x)] -> rw_cells psegsS m A [C8 (Z_to_bv 64 y)] ->
  0 <= x < 2^64 -> 0 <= y < 2^64 -> x = y.
Proof.
  intros m A x y R1 R2 X Y. pose proof (rw_cells_C8_eqS10 _ _ _ _ R1 R2) as E. apply (f_equal bv_unsigned) in E.
  rewrite !unsigned_lit in E by lia. exact E.
Qed.
 
Lemma nodup_split_neS10 : forall {A B} (f : A -> B) (l1 l2 : list A) x y,
  List.NoDup (map f (l1 ++ l2)) -> In x l1 -> In y l2 -> f x <> f y.
Proof.
  intros A B f l1. induction l1 as [|a l1 IH]; intros l2 x y ND Hx Hy; [contradiction|].
  cbn [map app] in ND. inversion ND as [|? ? NIN ND']; subst.
  destruct Hx as [<-|Hx].
  - intros E. apply NIN. rewrite E. apply in_map. apply in_or_app. right. exact Hy.
  - apply (IH l2 x y); [exact ND'| exact Hx| exact Hy].
Qed.
Lemma lib_arena4_S10 : forall (LA0 : list block) b4 b3 b2 b1, lib_arena (LA0 ++ [b4; b3; b2; b1]) = LA0 ++ [b4].
Proof.
  intros LA0 b4 b3 b2 b1. unfold lib_arena. rewrite length_app. cbn [length].
  replace (length LA0 + 4 - 3)%nat with (length LA0 + 1)%nat by lia.
  rewrite firstn_app, firstn_all2 by lia. replace (length LA0 + 1 - length LA0)%nat with 1%nat by lia. reflexivity.
Qed.
Lemma lib_scr_sepS10 {rc : runConstT} : forall st (LB LA LBL LA0 : list block) m b4 b3 b2 b1 sb b,
  RHEAP st (LB ++ LA ++ LBL) m -> LA = LA0 ++ [b4; b3; b2; b1] -> In sb (lib_arena LA) -> In b [b3; b2; b1] ->
  blk_addr sb + blk_size sb <= blk_addr b \/ blk_addr b + blk_size b <= blk_addr sb.
Proof.
  intros st LB LA LBL LA0 m b4 b3 b2 b1 sb b HP ELA Hsb Hb.
  pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND.
  assert (NDA : List.NoDup (map blk_id LA)).
  { rewrite !map_app in ND. apply NoDup_app_remove_l in ND. apply NoDup_app_remove_r in ND. exact ND. }
  rewrite ELA, lib_arena4_S10 in Hsb.
  assert (NE : blk_id sb <> blk_id b).
  { apply (nodup_split_neS10 blk_id (LA0 ++ [b4]) [b3; b2; b1] sb b); [| exact Hsb| exact Hb].
    rewrite <- app_assoc. cbn [app]. rewrite <- ELA. exact NDA. }
  apply (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP); [| | exact NE].
  - apply in_or_app. right. apply in_or_app. left. rewrite ELA.
    replace (LA0 ++ [b4; b3; b2; b1]) with ((LA0 ++ [b4]) ++ [b3; b2; b1]) by (rewrite <- app_assoc; reflexivity).
    apply in_or_app. left. exact Hsb.
  - apply in_or_app. right. apply in_or_app. left. rewrite ELA.
    replace (LA0 ++ [b4; b3; b2; b1]) with ((LA0 ++ [b4]) ++ [b3; b2; b1]) by (rewrite <- app_assoc; reflexivity).
    apply in_or_app. right. exact Hb.
Qed.
Lemma in_lib_arena10 : forall (LA : list block) x, In x (lib_arena LA) -> In x LA.
Proof. intros LA x H. unfold lib_arena in H. rewrite <- (firstn_skipn (length LA - 3) LA). apply in_or_app. left. exact H. Qed.
 
Lemma presS_curS10 : forall {rc : runConstT} F st (LA LBL : list block) m0 m m' sb pv (ivs : list (Z * Z)),
  RHEAP st (ac_lb F ++ LA ++ LBL) m0 -> sactx_ok F -> In sb LA ->
  blk_addr sb <= pv -> pv + 112 <= blk_addr sb + blk_size sb ->
  munch ivs m m' -> wmono psegsS m m' -> Forall (fun iv : Z * Z => pv <= fst iv /\ snd iv <= pv + 112) ivs ->
  presS F (winVS F) m m'.
Proof.
  intros rc F st LA LBL m0 m m' sb pv ivs HP AOK Hs S1 S2 MU WM FI a Ha HC.
  pose proof AOK as (A16 & ALO & ALS & AAB & AB47 & INB & PKC). pose proof (@ATOP_lo rc) as AL. unfold ARM_STACK_S in ALS.
  assert (HsL : In sb (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hs).
  pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HsL) as (R1 & R2 & R3 & R4 & R5).
  assert (G1 : AddrPS.img_lo <= PRELRO_LO) by (vm_compute; discriminate).
  assert (G2 : GLOBALS_TOP <= AddrPS.img_hi) by (vm_compute; discriminate).
  split; [| intros X; apply WM; exact X].
  apply MU. rewrite wa_unsigned by lia.
  assert (OUT : forall x, (x < pv \/ pv + 112 <= x) -> outside ivs x).
  { intros x Hx. clear MU. induction ivs as [|[l h] ivs IH]; cbn; [exact I|]. inversion FI as [|iv W' F1 F2]; subst. cbn in F1.
    split; [lia| apply IH; exact F2]. }
  unfold pclientS in HC. destruct HC as [[H1 H2]|[HC|[HC NU]]].
  - apply OUT. right. unfold S_DS_FRAME in *. lia.
  - destruct HC as (b & Hb & Hr).
    assert (HbL : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact Hb).
    pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND.
    assert (NE : blk_id b <> blk_id sb)
      by (apply (nodup_split_neS10 blk_id (ac_lb F) (LA ++ LBL) b sb ND Hb); apply in_or_app; left; exact Hs).
    destruct (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP HbL HsL NE); apply OUT; lia.
  - apply OUT. lia.
Qed.
Lemma set_pc_pc10 : forall (v : vmc) x, mv_pc (set_pc v x) = x.
Proof. intros [] x. reflexivity. Qed.
Lemma set_pc_fe10 : forall (v : vmc) x, mv_frame_end (set_pc v x) = mv_frame_end v.
Proof. intros [] x. reflexivity. Qed.
Lemma set_pc_prog10 : forall (v : vmc) x, mv_prog (set_pc v x) = mv_prog v.
Proof. intros [] x. reflexivity. Qed.



Lemma dw_s3x : forall (Q : machine_state -> Prop) (V u : Z) (v : vmc) (P : list byte) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= u < 2^16 -> AddrPS.img_hi <= V -> V + 648 <= 2^64 ->
  0 <= mv_pc v <= mv_frame_end v -> mv_frame_end v < 2^64 -> 0 <= mv_prog v -> mv_prog v + Z.of_nat (length P) <= V ->
  mv_frame_end v <= Z.of_nat (length P) ->
  mem_inv psegsS m -> rw_cells psegsS m V [C8 (Z_to_bv 64 (mv_prog v))] ->
  rw_cells psegsS m (V + 16) [C8 (Z_to_bv 64 (mv_pc v))] -> rw_cells psegsS m (V + 32) [C8 (Z_to_bv 64 (mv_frame_end v))] ->
  u8ro psegsS m (mv_prog v) P ->
  (forall (m' : mem) (y11 y12 : word),
     munch [(V + 16, V + 24)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     rw_cells psegsS m' V [C8 (Z_to_bv 64 (mv_prog v))] -> rw_cells psegsS m' (V + 16) [C8 (Z_to_bv 64 (P_aflag.u8_pc v))] ->
     u8ro psegsS m' (mv_prog v) P ->
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 V) x9 (Z_to_bv 64 (P_aflag.u8_val v P mod 7)) y11 y12
                           (Z_to_bv 64 (mv_frame_end v)) x14 x15 x16 x17 x18 x19 (Z_to_bv 64 (u mod 16385)) x21 x22 x23 x24 x25 x26 x27
                           x28 x29 x30 x31)
                      F (Z_to_bv 64 S_DP_J) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 V) x9 (Z_to_bv 64 u) x11 x12 x13 x14 x15 x16 x17
                        x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 S_DP_RET_U16) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros UR VLO VB PCR FEB PG PLO FEL MI CP CPC CFE PB K.
  eapply (dw_s3m _ V u (mv_pc v) (mv_frame_end v) m F fc); try eassumption; try lia.
  -  
    intros LT y10 y12.
    destruct (nth_error P (Z.to_nat (mv_pc v))) as [b|] eqn:NB; [| apply nth_error_None in NB; lia].
    eapply (dw_s3c _ V (mv_prog v) (mv_pc v) P b m F fc); try eassumption; try lia.
    intros m' y11 y12' MU WM MI' CP' CPC' PB'.
    assert (E1 : P_aflag.u8_val v P = bv_unsigned b).
    { unfold P_aflag.u8_val, zbyte_at. destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)); [rewrite NB; reflexivity| lia]. }
    assert (E2 : P_aflag.u8_pc v = mv_pc v + 1).
    { unfold P_aflag.u8_pc. destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)); lia. }
    rewrite E1, E2 in K. eapply K; eassumption.
  -  
    intros GE y10 y12.
    eapply dw_s3n.
    assert (E1 : P_aflag.u8_val v P = 0).
    { unfold P_aflag.u8_val. destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)); [lia| reflexivity]. }
    assert (E2 : P_aflag.u8_pc v = mv_pc v).
    { unfold P_aflag.u8_pc. destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)); lia. }
    rewrite E1, E2 in K. change (0 mod 7) with 0 in K.
    eapply (K m (Z_to_bv 64 (mv_pc v)) y12); [apply munch_refl| apply wmono_refl| exact MI| exact CP| exact CPC| exact PB].
Qed.

 
 
Definition push_lineS10 (wb flush inn cap rcx left : Z) : list Z :=
  s"def_push wb=" ++ sdecZ wb ++ s" flush=" ++ sdecZ flush ++ s" in=" ++ udecZ inn ++ s" cap=" ++ udecZ cap
  ++ s" rc=" ++ sdecZ rcx ++ s" left=" ++ udecZ left ++ nl.
Lemma push_lineS10_len : forall wb flush inn cap rcx left, 1 <= zlength (push_lineS10 wb flush inn cap rcx left) <= 239.
Proof.
  intros. unfold push_lineS10, zlength, nl. cbv delta [DslBytes.byte].
  pose proof (PA_model.sdecZ_length wb) as L1. pose proof (PA_model.sdecZ_length flush) as L2.
  pose proof (PA_model.udecZ_length inn) as L3. pose proof (PA_model.udecZ_length cap) as L4.
  pose proof (PA_model.sdecZ_length rcx) as L5. pose proof (PA_model.udecZ_length left) as L6.
  cbv delta [DslBytes.byte] in L1, L2, L3, L4, L5, L6.
  generalize dependent (sdecZ wb). generalize dependent (sdecZ flush). generalize dependent (udecZ inn).
  generalize dependent (udecZ cap). generalize dependent (sdecZ rcx). generalize dependent (udecZ left). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma push_lineS10_bytes : forall wb flush inn cap rcx left, Forall (fun ch => 0 <= ch < 256) (push_lineS10 wb flush inn cap rcx left).
Proof.
  intros. unfold push_lineS10, nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.
 
Lemma vnote_d_S_out_bytesS10 : forall l (d : DS), d_out_bytes (vnote_d_S true l d) = d_out_bytes d + zlength l.
Proof. intros l d. unfold PA_model.vnote_d. repeat match goal with |- context [if ?b then _ else _] => destruct b end; reflexivity. Qed.
Lemma mod64_mod32S10 : forall x, (x mod 2^64) mod 2^32 = x mod 2^32.
Proof. intros x. rewrite <- Znumtheory.Zmod_div_mod; [reflexivity| lia| lia| exists (2^32); reflexivity]. Qed.
Lemma land255_rangeS10 : forall h, 0 <= h -> 0 <= Z.land h 255 <= 255.
Proof.
  intros h H. assert (E : Z.land h 255 = h mod 256) by (change 255 with (Z.ones 8); apply Z.land_ones; lia).
  rewrite E. pose proof (Z.mod_pos_bound h 256 ltac:(lia)). lia.
Qed.
 
Lemma hexd_aux_lenS10 : forall f v acc,
  (length (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.hexdigits_aux f v acc) <= f + length acc)%nat.
Proof.
  induction f as [|f IH]; intros v acc; cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.hexdigits_aux]; [lia|].
  destruct (v =? 0); [lia|]. etransitivity; [apply IH|]. cbn [length]. lia.
Qed.
Lemma repeatN_aux_lenS10 : forall (k : nat) (v : Z) acc, length (DslBytes.repeatN_aux k v acc) = (k + length acc)%nat.
Proof. induction k as [|k IH]; intros v acc; cbn [DslBytes.repeatN_aux]; [reflexivity|]. rewrite IH. cbn [length]. lia. Qed.
Lemma hex8_lenS10 : forall v, (1 <= length (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.hex8 v) <= 20)%nat.
Proof.
  intros v. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.hex8, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.hexw. cbv zeta.
  rewrite length_app. unfold DslBytes.repeatN. rewrite repeatN_aux_lenS10, Nnat.Nat2N.id. cbn [length].
  pose proof (hexd_aux_lenS10 20 v []) as L. cbn [length] in L. lia.
Qed.
Lemma hexd_aux_bytesS10 : forall f v acc, Forall (fun ch => 0 <= ch < 256) acc ->
  Forall (fun ch => 0 <= ch < 256) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.hexdigits_aux f v acc).
Proof.
  induction f as [|f IH]; intros v acc H; cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.hexdigits_aux]; [exact H|].
  destruct (v =? 0); [exact H|]. apply IH. constructor; [| exact H].
  assert (E : Z.land v 15 = v mod 16) by (change 15 with (Z.ones 4); apply Z.land_ones; lia).
  pose proof (Z.mod_pos_bound v 16 ltac:(lia)). unfold DslBytes.hexdigit. rewrite E. destruct (v mod 16 <? 10); lia.
Qed.
Lemma repeatN_aux_bytesS10 : forall (k : nat) (v : Z) acc, 0 <= v < 256 -> Forall (fun ch => 0 <= ch < 256) acc ->
  Forall (fun ch => 0 <= ch < 256) (DslBytes.repeatN_aux k v acc).
Proof. induction k as [|k IH]; intros v acc Hv H; cbn [DslBytes.repeatN_aux]; [exact H|]. apply IH; [exact Hv|]. constructor; assumption. Qed.
Lemma hex8_bytesS10 : forall v, Forall (fun ch => 0 <= ch < 256) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.hex8 v).
Proof.
  intros v. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.hex8, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.hexw. cbv zeta.
  apply Forall_app. split.
  - unfold DslBytes.repeatN. apply repeatN_aux_bytesS10; [lia| constructor].
  - apply hexd_aux_bytesS10. constructor.
Qed.
Definition cnt_lineS10 (a b c e : Z) : list Z :=
  s"  tin=" ++ udecZ a ++ s" tout=" ++ udecZ b ++ s" adler=" ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.hex8 c
  ++ s" dtype=" ++ sdecZ e ++ nl.
Lemma cnt_lineS10_len : forall a b c e, 1 <= zlength (cnt_lineS10 a b c e) <= 239.
Proof.
  intros. unfold cnt_lineS10, zlength, nl. cbv delta [DslBytes.byte].
  pose proof (PA_model.udecZ_length a) as L1. pose proof (PA_model.udecZ_length b) as L2.
  pose proof (hex8_lenS10 c) as L3. pose proof (PA_model.sdecZ_length e) as L4.
  cbv delta [DslBytes.byte] in L1, L2, L3, L4.
  generalize dependent (udecZ a). generalize dependent (udecZ b).
  generalize dependent (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.hex8 c). generalize dependent (sdecZ e). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma nm_linePS_lenS10 : forall z, zlength (nm_linePS z) <= 239.
Proof.
  intros z. unfold nm_linePS. destruct (zs_msg z =? MSG_NULL).
  - unfold zlength. cbn. lia.
  - unfold zlength. rewrite firstn_length.
    match goal with |- context [Nat.min 239 ?k] => generalize (Nat.le_min_l 239 k); generalize (Nat.min 239 k) end.
    intros n Hn. lia.
Qed.
Lemma vnote_ob_stepS10 : forall l (D : DS), zlength l <= 239 -> d_out_bytes (PA_model.vnote_d true l D) <= d_out_bytes D + 239.
Proof.
  intros l D HL. assert (E : d_out_bytes (PA_model.vnote_d true l D) = d_out_bytes D + zlength l)
    by (unfold PA_model.vnote_d; repeat match goal with |- context [if ?b then _ else _] => destruct b end; reflexivity).
  rewrite E. lia.
Qed.
Lemma cnt_lineS10_bytes : forall a b c e, Forall (fun ch => 0 <= ch < 256) (cnt_lineS10 a b c e).
Proof.
  intros. unfold cnt_lineS10, nl.
  repeat first [apply hex8_bytesS10| apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app
               | apply bytes_ok_cons; [lia|]].
Qed.
 
Lemma implMD_modify_bindS10 : forall {B} (f : DS -> DS) (k : unit -> MD PState bptr DslZlibS.zt DslZlibS.zobj B) (d : DS) st Q ms,
  implM psegsS (k tt (f d)) st Q ms -> implM psegsS (bindD (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.modify f) k d) st Q ms.
Proof.
  intros B f k d st Q ms H0. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.modify.
  eapply implMD_bind with (Q1 := fun p s' ms' => p = (tt, f d) /\ s' = st /\ ms' = ms).
  - apply implMD_modify. apply evt_done. auto.
  - intros [] d' s' ms' (E & -> & ->). inversion E; subst. exact H0.
Qed.
 
Lemma implMD_hd_getS10 : forall {B} (id : Z) (k : GzHeader.gz_header -> MD PState bptr DslZlibS.zt DslZlibS.zobj B) (d : DS) st Q ms,
  implM psegsS (k (hd_lookup (zt_heads (d_t d)) id) d) st Q ms ->
  implM psegsS (bindD (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.hd_get id) k d) st Q ms.
Proof.
  intros B id k d st Q ms H. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.hd_get.
  eapply implMD_bind with (Q1 := fun r s' ms' => r = (hd_lookup (zt_heads (d_t d)) id, d) /\ s' = st /\ ms' = ms).
  - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.tget. apply PA_fr_lib.implMD_pure_bind. cbn [fst snd].
    apply implMD_ret. apply evt_done. auto.
  - intros a d' s' ms' (E & -> & ->). injection E as -> ->. exact H.
Qed.
 
Lemma def_flushes_mod7S10 : forall b, 0 <= b < 256 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.def_flushes (Z.to_N b mod 7) = b mod 7.
Proof.
  intros b Hb. assert (R : (0 <= b mod 7 < 7)) by (apply Z.mod_pos_bound; lia).
  replace (Z.to_N b mod 7)%N with (Z.to_N (b mod 7)) by (rewrite Z2N.inj_mod by lia; reflexivity).
  assert (C : b mod 7 = 0 \/ b mod 7 = 1 \/ b mod 7 = 2 \/ b mod 7 = 3 \/ b mod 7 = 4 \/ b mod 7 = 5 \/ b mod 7 = 6) by lia.
  destruct C as [E | [E | [E | [E | [E | [E | E]]]]]]; rewrite E; reflexivity.
Qed.


Lemma obyte_u8S10 : forall (v : vmc) P, P_u16_u64.obyte (mv_frame_end v) P (mv_pc v) = (P_aflag.u8_val v P, P_aflag.u8_pc v).
Proof. intros v P. unfold P_aflag.u8_val, P_aflag.u8_pc, P_u16_u64.obyte. destruct (mv_pc v <? mv_frame_end v); reflexivity. Qed.
Lemma set_pc_set_pcS10 : forall (v : vmc) a b, set_pc (set_pc v a) b = set_pc v b.
Proof. intros [] a b. reflexivity. Qed.
Lemma u16_u8S10 : forall (c : vmc) P,
  P_u16_u64.u16_fun (mv_frame_end c) P (mv_pc c)
  = (P_aflag.u8_val c P + 256 * P_aflag.u8_val (set_pc c (P_aflag.u8_pc c)) P,
     P_aflag.u8_pc (set_pc c (P_aflag.u8_pc c))).
Proof.
  intros c P. unfold P_u16_u64.u16_fun. rewrite obyte_u8S10.
  set (c1 := set_pc c (P_aflag.u8_pc c)).
  change (P_u16_u64.obyte (mv_frame_end c) P (P_aflag.u8_pc c)) with (P_u16_u64.obyte (mv_frame_end c1) P (mv_pc c1)).
  rewrite obyte_u8S10. reflexivity.
Qed.
Lemma bounded_simS10 : forall hp PAY CFG (d : DS) c, vm_rel hp PAY CFG d c -> vm_wf d ->
  Z.of_N (fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD.A26D.boundedD SC_OUT d))
    = fst (P_u16_u64.u16_fun (mv_frame_end c) (to_bytes (d_prog d)) (mv_pc c)) mod 16385
  /\ vm_rel hp PAY CFG (snd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD.A26D.boundedD SC_OUT d))
       (set_pc c (snd (P_u16_u64.u16_fun (mv_frame_end c) (to_bytes (d_prog d)) (mv_pc c))))
  /\ vm_wf (snd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD.A26D.boundedD SC_OUT d))
  /\ PA_model.dkeep d (snd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD.A26D.boundedD SC_OUT d)).
Proof.
  intros hp PAY CFG d c R WF. rewrite u16_u8S10.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD.A26D.u8D d) as [a0 d1] eqn:E1.
  pose proof (PA_model.u8_sim hp PAY CFG d c R WF) as S1. rewrite E1 in S1. cbn [fst snd] in S1. destruct S1 as (A1 & R1 & W1 & K1).
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD.A26D.u8D d1) as [a1 d2] eqn:E2.
  pose proof (PA_model.u8_sim hp PAY CFG d1 _ R1 W1) as S2. rewrite E2 in S2. cbn [fst snd] in S2. destruct S2 as (A2 & R2 & W2 & K2).
  assert (EB : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD.A26D.boundedD SC_OUT d = ((Z.to_N (a0 + 256 * a1) mod 16385)%N, d2)).
  { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD.A26D.boundedD, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD.A26D.u16D.
    rewrite E1. cbv beta iota. rewrite E2. reflexivity. }
  rewrite EB. cbn [fst snd].
  assert (P1 : d_prog d1 = d_prog d) by (destruct K1 as (X & _); exact X).
  rewrite P1 in A2.
  pose proof (P_aflag.u8_val_range c (to_bytes (d_prog d))) as G0.
  pose proof (P_aflag.u8_val_range (set_pc c (P_aflag.u8_pc c)) (to_bytes (d_prog d))) as G1.
  rewrite <- A1, <- A2 in *.
  split; [rewrite N2Z.inj_mod, Z2N.id by lia; reflexivity|].
  split; [rewrite set_pc_set_pcS10 in R2; exact R2|].
  split; [exact W2|].
  eapply PA_model.dkeep_trans; [exact K1| exact K2].
Qed.
Lemma prstep_transS10 : forall d1 d2 d3, PA_model.prstep d1 d2 -> PA_model.prstep d2 d3 -> PA_model.prstep d1 d3.
Proof.
  intros d1 d2 d3 (p & r & -> & B1 & R1) (q & s & -> & B2 & R2).
  exists q, s. split; [destruct d1; reflexivity|]. destruct d1; cbn in *.
  pose proof (Z.max_spec d_pc d_fe). pose proof (Z.max_spec p d_fe). split; [lia| tauto].
Qed.
Lemma bounded_prstepS10 : forall cap (d : DS),
  PA_model.prstep d (snd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD.A26D.boundedD cap d)).
Proof.
  intros cap d.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD.A26D.u8D d) as [a0 d1] eqn:E1.
  pose proof (PA_model.u8D_prstep d) as P1. rewrite E1 in P1. cbn [snd] in P1.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD.A26D.u8D d1) as [a1 d2] eqn:E2.
  pose proof (PA_model.u8D_prstep d1) as P2. rewrite E2 in P2. cbn [snd] in P2.
  assert (EB : snd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD.A26D.boundedD cap d) = d2).
  { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD.A26D.boundedD, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD.A26D.u16D.
    rewrite E1. cbv beta iota. rewrite E2. reflexivity. }
  rewrite EB. eapply prstep_transS10; [exact P1| exact P2].
Qed.
 
Lemma lor256_u64S10 : forall h, 0 <= h < 2^64 -> 0 <= Z.lor h 256 < 2^64.
Proof.
  intros h Hh. assert (N0 : 0 <= Z.lor h 256) by (apply Z.lor_nonneg; lia). split; [exact N0|].
  assert (P0 : 0 < Z.lor h 256).
  { destruct (Z.eq_dec (Z.lor h 256) 0) as [E|NE]; [| lia]. exfalso. apply Z.lor_eq_0_iff in E. lia. }
  apply (proj2 (Z.log2_lt_pow2 (Z.lor h 256) 64 P0)).
  rewrite Z.log2_lor by lia. apply Z.max_lub_lt.
  - destruct (Z.eq_dec h 0) as [->|NH]; [cbn; lia|]. apply (proj1 (Z.log2_lt_pow2 h 64 ltac:(lia))). lia.
  - cbn. lia.
Qed.
 
Lemma hstore_dinvS10 : forall (d : DS) i kind (o' : DslZlibS.zobj) n',
  dinv d -> lib_payload (Some o') = true -> 1 <= kind <= 64 -> 0 <= n' < 2^64 ->
  dinv (sd_h d (set_nthN i (d_h d) {| h_kind := kind; h_p := Some o'; h_n := n' |})).
Proof.
  intros d i kind o' n' D Hl Hk Hn'. pose proof (vw_h_len _ (di_wf _ D)) as Hlen.
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SpinePure.dinv_set_h; [exact D| rewrite length_set_nthN; exact Hlen| | |].
  - rewrite set_nthN_set_nth. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SpinePure.Forall_set_nth;
      [exact (vw_h _ (di_wf _ D))| cbn; lia].
  - rewrite set_nthN_set_nth. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SpinePure.Forall_set_nth;
      [exact (di_h0 _ D)| cbn; intros; lia].
  - rewrite set_nthN_set_nth. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SpinePure.Forall_set_nth;
      [exact (di_bytes _ D)| intros bs [E|E]; injection E as E2; subst o'; discriminate Hl].
Qed.
Lemma d_h_sd_hS10 : forall (d : DS) hs, d_h (sd_h d hs) = hs.
Proof. intros d hs. destruct d; reflexivity. Qed.
Lemma hstore_mf0S10 : forall k (d0 d : DS) hs, mf k d0 d -> mf 0 d (sd_h d hs).
Proof.
  intros k d0 d hs F. pose proof (mf_pc _ _ _ F). pose proof (mf_fe _ _ _ F).
  destruct d; constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity.
Qed.

 
Lemma prstep_steps10P : forall (d1 d2 : DS), PA_model.prstep d1 d2 -> d_steps d2 = d_steps d1.
Proof. intros d1 d2 (p & r & -> & _). destruct d1; reflexivity. Qed.

Section Arm10S.
  Context {rc : runConstT}.
  Variable zstepS : N -> MD PState bptr DslZlibS.zt DslZlibS.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_gz : GzStateS.gzst -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zser_def : DslZlibS.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlibS.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz : DslZlibS.zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd : DslZlibS.zt -> Z -> list Z.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> zstrm -> deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> zstrm -> inflate_state -> Prop.
  Variable gz_rhinv : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable gz_whinv : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
  Variable srep_def : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.
   
  Variable PS10 : DS -> Prop.
  #[local] Abbreviation KD := (ZArmsD.zkillD_def raw_malloc raw_free).
  #[local] Abbreviation KI := (ZArmsD.zkillD_inf raw_malloc raw_free).
  #[local] Abbreviation KG := (ZArmsD.zkillD_gz raw_malloc raw_free).

   
  Hypothesis LR_FRAME : LR_FRAME_lawS librep.
  Hypothesis LR_VM : LR_VM_lawS librep.
  Hypothesis LR_KINDS : LR_KINDS_lawS gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.
  Hypothesis LR_ZSTRM : LR_ZSTRM_lawS librep.
  

  Hypothesis LR_HP_NZ : LR_HP_NZ_lawS hp.
  Hypothesis LR_FA_READY : LR_FA_READY_lawS librep.
   
  Hypothesis LR_SLOT_DEF : LR_SLOT_DEF_lawS librep srep_def.
  Hypothesis LR_BLKS : LR_BLKS_lawS librep.
  Hypothesis LR_ZTINV : LR_ZTINV_lawS librep.
  Hypothesis LR_DEF_HN_SET : LR_DEF_HN_SET_stmt librep.
   
  Hypothesis LR_DEF_MSG : LR_DEF_MSG_stmt librep.
  Hypothesis LRC_CELLS : LibRepCur_def_cells_r2_stmt librep hp.
  Hypothesis LRC_FRAME : LibRepCur_def_frame_r2_stmt librep hp.
  Hypothesis LRC_CNT : LibRepCur_def_cnt_r2_stmt librep hp.
   
  Hypothesis LR_WA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DP.Tr2.Sites.LibRepDef_r2.LR_WORDS_APART_stmt librep.
  Hypothesis LR_HP_NONE : LR_HP_NONE_lawS hp.
  Hypothesis LR_HP_SOME : LR_HP_SOME_lawS hp.
   
  Hypothesis TW : towrite_stmt.
   
  Hypothesis KILL : KILL_S_stmt KD KI KG librep hp.
  Hypothesis HPUT : hput_siteS_stmt KD KI KG gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.
  Hypothesis KEEPFILE : forall (kind : Z) (bs : list Z) (pv : Z), (kind = K_RAW \/ kind = K_ZBUF) -> 0 < pv < 2^64 ->
    pend_lawsS KD KI KG gz_defrep gz_infrep gz_rhinv gz_whinv librep hp
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.keep_capS.keep_viewS librep bs pv)
      kind (DslZlibS.obj_of_kind kind bs) pv (Z.of_N (lengthN bs)).
   
  Hypothesis Z10S : zstepS 10%N = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_def_push_r2 raw_malloc raw_free ps_so set_so_ps.
  Hypothesis MPS10 : forall F d s m, MemInvS librep hp F d s m -> PS10 d.
  Hypothesis BK10S : BudLift.bud_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd PS10 10%N.
  Hypothesis BKK10S : BlkLift.blk_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd PS10 10%N.
   
  Hypothesis WD : want_def_site_stmtOS_stmt gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.
  Hypothesis STAGE : stage_siteS_stmt librep hp.
  Hypothesis DPUSH : deflate_push_siteOS_stmt librep hp srep_def.
  Hypothesis NOTE : note_siteGS_stmt.
  Hypothesis REP : report_siteGPS_stmt.
  Hypothesis MSG : note_msg_siteOS_stmt.
  Hypothesis KEEP : keep_cur_defO_stmtS_stmt gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.
  Hypothesis MRF : minvc_reframe_hS_stmt librep hp.

   
  Lemma S_A10_of_core :
    arm_stmtSx zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 10%N ->
    S_A10.S_A10_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof using MPS10 BK10S BKK10S.
    intros CORE. unfold S_A10.S_A10_stmt.
    exact (ArmBudS.arm_stmtSxB_of zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp PS10 10%N
             MPS10 CORE BK10S BKK10S).
  Qed.

   
  Lemma defpush10_keep_tail :
    forall (F : actxS),
    forall (d : dstate bptr zt zobj),
    forall (st : PState),
    forall (s8 s9 s10 s11 : bv 64),
    forall (sv : list (bv 64)),
    forall (m : forall _ : bv 64, option (bv 8)),
    forall (AOK : sactx_ok F),
    forall (c : vmc),
    forall (LSV : eq (Datatypes.length sv) 13%nat),
    let SPD : Z := Z.sub (ac_sp F) S_DS_FRAME in
    forall (LA LBL : list block),
    forall (V : VAT psegsS m (Z.add (ac_sp F) S_V_OFF) c),
    forall (HP : RHEAP st (app (ac_lb F) (app LA LBL)) m),
    forall (A16 : eq (Z.modulo (ac_sp F) 16) 0),
    forall (ALO : Z.le ATOP (ac_lo F)),
    forall (ALS : Z.le (Z.add (ac_lo F) ARM_STACK_S) SPD),
    forall (AAB : Z.le (Z.add (ac_sp F) S_TR_FRAME) (ac_ab F)),
    forall (AB47 : Z.le (ac_ab F) (Z.pow 2 47)),
    forall (RM3 : Z.lt (Z.add (d_out_bytes d) ARM_OUT_MAX) (Z.pow 2 62)),
    forall (lo1 : list (bv 8)),
    forall (hi1 : list (bv 8)),
    forall (slot : N),
    forall (hnv : Z),
    forall (d2 : dstate bptr zt zobj),
    forall (st2 : PState),
    forall (m2 : forall _ : bv 64, option (bv 8)),
    forall (pv : Z),
    forall (MF2 : mf (Z.add 6 GzCloseM.GZCLOSE_TICKS_S) d d2),
    forall (SLT : N.lt slot 16),
    forall (A2 : Z),
    forall (Z1 : Z.lt 0 A2),
    forall (Z2 : eq (Z.modulo A2 16) 0),
    forall (Z3 : Z.le 0 16400),
    forall (Z4 : Z.le (Z.add A2 16400) ATOP),
    forall (Z5 : or (Z.le (Z.add A2 16400) AddrPS.img_lo) (Z.le AddrPS.img_hi A2)),
    forall (PRA : presS F (winArmS F) m m2),
    forall (inb : list Z),
    forall (d3 : dstate bptr zt zobj),
    forall (m4 : forall _ : bv 64, option (bv 8)),
    forall (c4 : vmc),
    forall (K34 : PA_model.dkeep d2 d3),
    forall (MF34 : mf 0 d2 d3),
    forall (PR34 : presS F (winVS F) m2 m4),
    forall (LA4 LBL4 : list block),
    forall (HP4 : RHEAP st2 (app (ac_lb F) (app LA4 LBL4)) m4),
    forall (PVP4 : Z.lt 0 pv),
    forall (PVT4 : Z.le (Z.add pv 112) ATOP),
    forall (m5 : forall _ : bv 64, option (bv 8)),
    forall (MU5 : munch (cons (pair (Z.add (Z.add (ac_sp F) S_V_OFF) 16) (Z.add (Z.add (ac_sp F) S_V_OFF) 24)) nil) m4 m5),
    forall (WM5 : wmono psegsS m4 m5),
    forall (u16p : Z),
    forall (u16v : Z),
    forall (d4 : dstate bptr zt zobj),
    forall (KbO : eq (d_out_bytes d4) (d_out_bytes d3)),
    forall (m6 : forall _ : bv 64, option (bv 8)),
    forall (MU6 : munch (cons (pair (Z.add (Z.add (ac_sp F) S_V_OFF) 16) (Z.add (Z.add (ac_sp F) S_V_OFF) 24)) nil) m5 m6),
    forall (WM6 : wmono psegsS m5 m6),
    forall (pc6 : Z),
    forall (d5 : dstate bptr zt zobj),
    forall (fl8 : Z),
    forall (K5O : eq (d_out_bytes d5) (d_out_bytes d4)),
    forall (CAPR : and (Z.le 0 (Z.modulo u16v 16385)) (Z.lt (Z.modulo u16v 16385) 16385)),
    forall (sp1 : bptr),
    forall (SA St : Z),
    forall (INs : In (pair (pair sp1 SA) St) (lib_arena LA4)),
    forall (PVA : eq pv (Z.add SA 16)),
    forall (PVE : Z.le (Z.add pv 112) (Z.add SA St)),
    forall (m7 : forall _ : bv 64, option (bv 8)),
    forall (MU7 : munch (cons (pair pv (Z.add pv 12)) (cons (pair (Z.add pv 24) (Z.add pv 36)) nil)) m6 m7),
    forall (WM7 : wmono psegsS m6 m7),
    forall (loc7 : list (bv 8)),
    forall (ds' : deflate_state),
    forall (zr : ZRet),
    forall (MF4' : mf 0 d3 d4),
    forall (MF5' : mf 0 d4 d5),
    forall (m8 : forall _ : bv 64, option (bv 8)),
    forall (RCR : and (Z.le (Z.opp (Z.pow 2 31)) (zr_rc zr)) (Z.lt (zr_rc zr) (Z.pow 2 31))),
    forall (OUTR : and (Z.le 0 (zlength (zr_output zr))) (Z.le (zlength (zr_output zr)) (Z.modulo u16v 16385))),
    forall (OUTB : Forall (fun b : Z => and (Z.le 0 b) (Z.lt b 256)) (zr_output zr)),
    forall (e'' : handle zobj),
    forall (Dt : dstate bptr zt zobj),
    forall (PR78 : presS F (fun _ : Z => False) m7 m8),
    forall (WF8 : vm_wf d5),
    forall (c9 : vmc),
    forall (m9 : forall _ : bv 64, option (bv 8)),
    forall (MU9 : munch (cons (pair (Z.add (Z.add (ac_sp F) S_V_OFF) 192) (Z.add (Z.add (ac_sp F) S_V_OFF) 576)) nil) m8 m9),
    forall (WM9 : wmono psegsS m8 m9),
    forall (DIt : dinv Dt),
    forall (PWS9' : eq (pws c9) (pws (set_pc c4 pc6))),
    forall (m10 : forall _ : bv 64, option (bv 8)),
    forall (PR10 : presS F (winVS F) m9 m10),
    forall (SO10 : rw_cells psegsS m10 (Z.add PDSL_STATICS 16) (cons (C8 (Z_to_bv 64 (Z.add A2 16))) nil)),
    forall (WF10 : vm_wf (PA_model.vnote_d true (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl)))))))))))) Dt)),
    forall (OUT10 : bytes_at psegsS m10 (Z.add A2 16) (to_bytes (zr_output zr))),
    forall (m11 : forall _ : bv 64, option (bv 8)),
    forall (PR11 : presS F (winVS F) m10 m11),
    forall (MU11 : munch (noteW_GS F SPD) m10 m11),
    forall (WM11 : wmono psegsS m10 m11),
    forall (VDH : forall (l : list Z) (D : dstate bptr zt zobj), eq (d_h (PA_model.vnote_d true l D)) (d_h D)),
    forall (PV11 : forall (cc : vmc) (_ : eq (pws cc) (pws (set_pc c4 pc6))), eq (nthN slot (pws cc) 0) pv),
    forall (WF11 : vm_wf (PA_model.vnote_d true (firstn 239 (report_line (s "def_push") (zr_rc zr) (zr_output zr))) (PA_model.vnote_d true (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl)))))))))))) Dt))),
    forall (FL : forall x : list Z, Z.le (zlength (firstn 239 x)) 239),
    forall (m12 : forall _ : bv 64, option (bv 8)),
    forall (PR12 : presS F (winVS F) m11 m12),
    forall (MU12 : munch (noteW_GS F SPD) m11 m12),
    forall (WM12 : wmono psegsS m11 m12),
    forall (WF12 : vm_wf (PA_model.vnote_d true (app (s "  tin=") (app (udecZ (zs_total_in (zr_strm zr))) (app (s " tout=") (app (udecZ (zs_total_out (zr_strm zr))) (app (s " adler=") (app (hex8 (zs_adler (zr_strm zr))) (app (s " dtype=") (app (sdecZ (zs_data_type (zr_strm zr))) nl)))))))) (PA_model.vnote_d true (firstn 239 (report_line (s "def_push") (zr_rc zr) (zr_output zr))) (PA_model.vnote_d true (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl)))))))))))) Dt)))),
    forall (st13 : PState),
    forall (w0d w1d w2d w3d w4d w5d w6d w7d w8d w9d w10d w11d w12d w13d w14d : bv 64),
    forall (FR13 : bvmap 5 (bv 64)),
    forall (fc13 : bv 32),
    forall (m13 : forall _ : bv 64, option (bv 8)),
    forall (FC13 : frm0 fc13),
    forall (MC13 : MemInvSc librep hp F (PA_model.vnote_d true (nm_linePS (zr_strm zr)) (PA_model.vnote_d true (app (s "  tin=") (app (udecZ (zs_total_in (zr_strm zr))) (app (s " tout=") (app (udecZ (zs_total_out (zr_strm zr))) (app (s " adler=") (app (hex8 (zs_adler (zr_strm zr))) (app (s " dtype=") (app (sdecZ (zs_data_type (zr_strm zr))) nl)))))))) (PA_model.vnote_d true (firstn 239 (report_line (s "def_push") (zr_rc zr) (zr_output zr))) (PA_model.vnote_d true (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl)))))))))))) Dt)))) st13 m13 (P_vnote.vnote_vmc_f true (nm_linePS (zr_strm zr)) (P_vnote.vnote_vmc_f true (app (s "  tin=") (app (udecZ (zs_total_in (zr_strm zr))) (app (s " tout=") (app (udecZ (zs_total_out (zr_strm zr))) (app (s " adler=") (app (hex8 (zs_adler (zr_strm zr))) (app (s " dtype=") (app (sdecZ (zs_data_type (zr_strm zr))) nl)))))))) (P_vnote.vnote_vmc_f true (firstn 239 (report_line (s "def_push") (zr_rc zr) (zr_output zr))) (P_vnote.vnote_vmc_f true (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl)))))))))))) c9 (zlength (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl))))))))))))) (P_vnote.vnote_emitted c9 (zlength (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl))))))))))))))) (zlength (firstn 239 (report_line (s "def_push") (zr_rc zr) (zr_output zr)))) (P_vnote.vnote_emitted (P_vnote.vnote_vmc_f true (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl)))))))))))) c9 (zlength (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl))))))))))))) (P_vnote.vnote_emitted c9 (zlength (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl))))))))))))))) (zlength (firstn 239 (report_line (s "def_push") (zr_rc zr) (zr_output zr)))))) (zlength (app (s "  tin=") (app (udecZ (zs_total_in (zr_strm zr))) (app (s " tout=") (app (udecZ (zs_total_out (zr_strm zr))) (app (s " adler=") (app (hex8 (zs_adler (zr_strm zr))) (app (s " dtype=") (app (sdecZ (zs_data_type (zr_strm zr))) nl))))))))) (P_vnote.vnote_emitted (P_vnote.vnote_vmc_f true (firstn 239 (report_line (s "def_push") (zr_rc zr) (zr_output zr))) (P_vnote.vnote_vmc_f true (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl)))))))))))) c9 (zlength (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl))))))))))))) (P_vnote.vnote_emitted c9 (zlength (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl))))))))))))))) (zlength (firstn 239 (report_line (s "def_push") (zr_rc zr) (zr_output zr)))) (P_vnote.vnote_emitted (P_vnote.vnote_vmc_f true (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl)))))))))))) c9 (zlength (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl))))))))))))) (P_vnote.vnote_emitted c9 (zlength (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl))))))))))))))) (zlength (firstn 239 (report_line (s "def_push") (zr_rc zr) (zr_output zr)))))) (zlength (app (s "  tin=") (app (udecZ (zs_total_in (zr_strm zr))) (app (s " tout=") (app (udecZ (zs_total_out (zr_strm zr))) (app (s " adler=") (app (hex8 (zs_adler (zr_strm zr))) (app (s " dtype=") (app (sdecZ (zs_data_type (zr_strm zr))) nl))))))))))) (zlength (nm_linePS (zr_strm zr))) (P_vnote.vnote_emitted (P_vnote.vnote_vmc_f true (app (s "  tin=") (app (udecZ (zs_total_in (zr_strm zr))) (app (s " tout=") (app (udecZ (zs_total_out (zr_strm zr))) (app (s " adler=") (app (hex8 (zs_adler (zr_strm zr))) (app (s " dtype=") (app (sdecZ (zs_data_type (zr_strm zr))) nl)))))))) (P_vnote.vnote_vmc_f true (firstn 239 (report_line (s "def_push") (zr_rc zr) (zr_output zr))) (P_vnote.vnote_vmc_f true (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl)))))))))))) c9 (zlength (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl))))))))))))) (P_vnote.vnote_emitted c9 (zlength (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl))))))))))))))) (zlength (firstn 239 (report_line (s "def_push") (zr_rc zr) (zr_output zr)))) (P_vnote.vnote_emitted (P_vnote.vnote_vmc_f true (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl)))))))))))) c9 (zlength (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl))))))))))))) (P_vnote.vnote_emitted c9 (zlength (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl))))))))))))))) (zlength (firstn 239 (report_line (s "def_push") (zr_rc zr) (zr_output zr)))))) (zlength (app (s "  tin=") (app (udecZ (zs_total_in (zr_strm zr))) (app (s " tout=") (app (udecZ (zs_total_out (zr_strm zr))) (app (s " adler=") (app (hex8 (zs_adler (zr_strm zr))) (app (s " dtype=") (app (sdecZ (zs_data_type (zr_strm zr))) nl))))))))) (P_vnote.vnote_emitted (P_vnote.vnote_vmc_f true (firstn 239 (report_line (s "def_push") (zr_rc zr) (zr_output zr))) (P_vnote.vnote_vmc_f true (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl)))))))))))) c9 (zlength (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl))))))))))))) (P_vnote.vnote_emitted c9 (zlength (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl))))))))))))))) (zlength (firstn 239 (report_line (s "def_push") (zr_rc zr) (zr_output zr)))) (P_vnote.vnote_emitted (P_vnote.vnote_vmc_f true (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl)))))))))))) c9 (zlength (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl))))))))))))) (P_vnote.vnote_emitted c9 (zlength (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl))))))))))))))) (zlength (firstn 239 (report_line (s "def_push") (zr_rc zr) (zr_output zr)))))) (zlength (app (s "  tin=") (app (udecZ (zs_total_in (zr_strm zr))) (app (s " tout=") (app (udecZ (zs_total_out (zr_strm zr))) (app (s " adler=") (app (hex8 (zs_adler (zr_strm zr))) (app (s " dtype=") (app (sdecZ (zs_data_type (zr_strm zr))) nl))))))))))) (zlength (nm_linePS (zr_strm zr)))))),
    forall (FRc13 : rw_cells psegsS m13 SPD (cons (CB 232 loc7) (map C8 sv))),
    forall (PR13 : presS F (winVS F) m12 m13),
    forall (MU13 : munch (noteW_GS F SPD) m12 m13),
    forall (WM13 : wmono psegsS m12 m13),
    forall (NTHT' : eq (nthN slot (d_h Dt) h_empty) {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := Z.lor hnv DEF_USED |}),
    forall (DtO : eq (d_out_bytes Dt) (d_out_bytes d5)),
    forall (DtP : and (eq (d_pc Dt) (d_pc d5)) (eq (d_fe Dt) (d_fe d5))),
    forall (MFh : mf 0 d5 Dt),
    forall (LOC0 : GzLocaleP.LOCALE_OK psegsS m (Z_to_bv 64 RATP)),
    forall (RM2 : d_alloc_n d + ARM_TICKS_MAX < 2^31),
    implM psegsS (bindD (ZArmsD.keepD raw_malloc raw_free K_ZBUF (zr_output zr)) (fun _ : unit => ret (if orb (Z.eqb (zr_rc zr) Z_OK) (Z.eqb (zr_rc zr) Z_STREAM_END) then DSL_OK else DSL_LIBERR)) (PA_model.vnote_d true (nm_linePS (zr_strm zr)) (PA_model.vnote_d true (app (s "  tin=") (app (udecZ (zs_total_in (zr_strm zr))) (app (s " tout=") (app (udecZ (zs_total_out (zr_strm zr))) (app (s " adler=") (app (hex8 (zs_adler (zr_strm zr))) (app (s " dtype=") (app (sdecZ (zs_data_type (zr_strm zr))) nl)))))))) (PA_model.vnote_d true (firstn 239 (report_line (s "def_push") (zr_rc zr) (zr_output zr))) (PA_model.vnote_d true (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl)))))))))))) Dt))))) st13 (arm_postS librep hp F 10 d m sv (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) (MS (mkR (Z_to_bv 64 S_DP_RET_NMSG) (wz SPD) (wz (ac_gp F)) (wz RATP) w0d w1d w2d (Z_to_bv 64 (Z.add (ac_sp F) S_V_OFF)) (Z_to_bv 64 (zlength inb)) w3d w4d w5d w6d w7d w8d w9d w10d (Z_to_bv 64 pv) (Z_to_bv 64 (zr_rc zr)) (Z_to_bv 64 (Z.modulo u16v 16385)) (Z_to_bv 64 (Z.modulo fl8 7)) (Z_to_bv 64 (zlength (zr_output zr))) (Z_to_bv 64 S_DP_STATICS) s8 s9 s10 s11 w11d w12d w13d w14d) FR13 (Z_to_bv 64 S_DP_RET_NMSG) fc13 None m13 (seg_rom psegsS)).
  Proof using HPUT KEEP KEEPFILE KILL LR_FRAME.
    intros F d st s8 s9 s10 s11 sv m AOK c LSV SPD LA LBL V HP A16 ALO ALS AAB AB47 RM3 lo1 hi1 slot hnv d2 st2 m2 pv MF2 SLT A2 Z1 Z2 Z3 Z4 Z5 PRA inb d3 m4 c4 K34 MF34 PR34 LA4 LBL4 HP4 PVP4 PVT4 m5 MU5 WM5 u16p u16v d4 KbO m6 MU6 WM6 pc6 d5 fl8 K5O CAPR sp1 SA St INs PVA PVE m7 MU7 WM7 loc7 ds' zr MF4' MF5' m8 RCR OUTR OUTB e'' Dt PR78 WF8 c9 m9 MU9 WM9 DIt PWS9' m10 PR10 SO10 WF10 OUT10 m11 PR11 MU11 WM11 VDH PV11 WF11 FL m12 PR12 MU12 WM12 WF12 st13 w0d w1d w2d w3d w4d w5d w6d w7d w8d w9d w10d w11d w12d w13d w14d FR13 fc13 m13 FC13 MC13 FRc13 PR13 MU13 WM13 NTHT' DtO DtP MFh LOC0 RM2.
    try clearbody c9. try clearbody Dt. try clearbody e''. try clearbody pc6. try clearbody fl8. try clearbody loc7.
    try clearbody lo1. try clearbody hi1. try clearbody u16v. try clearbody u16p. try clearbody d4.
    try clear AL AH.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
     
    lazymatch type of MC13 with
    | MemInvSc _ _ _ (PA_model.vnote_d true ?l4 (PA_model.vnote_d true ?l3 (PA_model.vnote_d true ?l2 (PA_model.vnote_d true ?l1 Dt)))) _ _ _ =>
        set (L1 := l1) in *; set (L2 := l2) in *; set (L3 := l3) in *; set (L4 := l4) in *
    end.
    assert (LL1 : zlength L1 <= 239)
      by (unfold L1; exact (proj2 (push_lineS10_len (WB_OF hnv) (fl8 mod 7) (zlength inb) (u16v mod 16385) (zr_rc zr) (zlength inb - zr_consumed zr)))).
    assert (LL2 : zlength L2 <= 239) by (unfold L2; exact (FL _)).
    assert (LL3 : zlength L3 <= 239)
      by (unfold L3; exact (proj2 (cnt_lineS10_len (zs_total_in (zr_strm zr)) (zs_total_out (zr_strm zr)) (zs_adler (zr_strm zr)) (zs_data_type (zr_strm zr))))).
    assert (LL4 : zlength L4 <= 239) by (unfold L4; exact (nm_linePS_lenS10 (zr_strm zr))).
    assert (OBT : d_out_bytes Dt + 239 * 5 < 2^63).
    { rewrite DtO.
      pose proof K34 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & K3O & _).
      pose proof (mf_out_bytes _ _ _ MF2) as OBM. rewrite K5O, KbO, K3O.
      clear - OBM RM3; try unfold ARM_OUT_MAX in *; try unfold ARM_NOTES_MAX in *;
      try unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseM.GZCLOSE_TICKS_S in *; lia. }
    pose proof (vnote_ob_stepS10 L1 Dt LL1) as QB1.
    pose proof (vnote_ob_stepS10 L2 (PA_model.vnote_d true L1 Dt) LL2) as QB2.
    pose proof (vnote_ob_stepS10 L3 (PA_model.vnote_d true L2 (PA_model.vnote_d true L1 Dt)) LL3) as QB3.
    assert (DI13 : dinv (PA_model.vnote_d true L4 (PA_model.vnote_d true L3 (PA_model.vnote_d true L2 (PA_model.vnote_d true L1 Dt))))).
    { apply PA_model.vnote_d_dinv; [exact LL4| clear - QB1 QB2 QB3 OBT; lia|].
      apply PA_model.vnote_d_dinv; [exact LL3| clear - QB1 QB2 OBT; lia|].
      apply PA_model.vnote_d_dinv; [exact LL2| clear - QB1 OBT; lia|].
      apply PA_model.vnote_d_dinv; [exact LL1| clear - OBT; lia|].
      exact DIt. }
    pose proof MC13 as (_ & _ & _ & _ & WF13 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI13 & _ & _).
    pose proof (vw_cur _ WF13) as (_ & PC13 & _).
    destruct (proj1 (MemInvSc_NL librep hp F _ st13 m13 _) MC13) as (LA13 & LBL13 & MNL13 & LR13).
     
    assert (SO13 : rw_cells psegsS m13 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]).
    { eapply rw_cells_transport;
        [eapply rw_cells_transport; [eapply rw_cells_transport; [exact SO10| exact MU11| exact WM11|]| exact MU12| exact WM12|]
        | exact MU13| exact WM13|];
        cbn; clear - AL ALO ALS A16 AAB AB47; cbv [PDSL_STATICS] in *; unfold SPD, S_V_OFF, S_DS_FRAME, ARM_STACK_S, S_TR_FRAME in *; lia. }
    assert (OUT13 : bytes_at psegsS m13 (A2 + 16) (to_bytes (zr_output zr))).
    { eapply bytes_at_transport; [eapply bytes_at_transport; [eapply bytes_at_transport; [exact OUT10| exact MU11|]| exact MU12|]| exact MU13|];
        rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.ModelInv.length_to_bytes; cbn;
        clear - Z1 Z2 Z3 Z4 Z5 AH AL ALO ALS A16 OUTR CAPR; unfold zlength in OUTR; unfold S_V_OFF, SPD, S_DS_FRAME, ARM_STACK_S in *; lia. }
     
    pose proof MNL13 as (_ & _ & _ & _ & SCR13 & HP13 & _).
    pose proof SCR13 as (_ & _ & _ & _ & LA0' & pp1 & pp2 & pp3 & pp4 & A1' & A2' & A3' & A4' & _ & _ & _ & ELA13 & SCC13 & _ & _ & _).
    pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) SCC13) as [_ SCC234]. cbn [cells_size csize Nat.add] in SCC234.
    pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) SCC234) as [SD16 _].
    replace (PDSL_STATICS + 8 + Z.of_nat 8) with (PDSL_STATICS + 16) in SD16 by lia.
    assert (IN2L13 : In (pp2, A2', 16400) (ac_lb F ++ LA13 ++ LBL13)).
    { apply in_or_app; right; apply in_or_app; left; rewrite ELA13; apply in_or_app; right; right; right; left; reflexivity. }
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP13 IN2L13) as (X1 & X2 & X3 & X4 & X5). cbn in X1, X2, X3, X4, X5.
    assert (EA2 : A2' = A2).
    { pose proof (rw_cells_C8_eqS10 _ _ _ _ SD16 SO13) as E. apply (f_equal bv_unsigned) in E.
      rewrite !unsigned_lit in E by (clear - X1 X4 Z1 Z4 AH; lia). clear - E; lia. }
    subst A2'.
     
    assert (WV : forall a, winVS F a -> winArmS F a) by (intros a X; left; exact X).
    assert (PR45 : presS F (winArmS F) m4 m5).
    { eapply (presS_store10g F st (LA ++ LBL) m m4 m5 (winArmS F) (ac_sp F + S_V_OFF + 16) (ac_sp F + S_V_OFF + 24));
        [exact HP| exact AOK| clear; unfold S_V_OFF, S_DS_FRAME; lia| exact MU5| exact WM5|].
      intros a Ha. left. unfold winVS. lia. }
    assert (PR56 : presS F (winArmS F) m5 m6).
    { eapply (presS_store10g F st (LA ++ LBL) m m5 m6 (winArmS F) (ac_sp F + S_V_OFF + 16) (ac_sp F + S_V_OFF + 24));
        [exact HP| exact AOK| clear; unfold S_V_OFF, S_DS_FRAME; lia| exact MU6| exact WM6|].
      intros a Ha. left. unfold winVS. lia. }
    assert (PR67 : presS F (winVS F) m6 m7).
    { eapply (presS_curS10 F _ LA4 LBL4 m4 m6 m7 (sp1, SA, St) pv [(pv, pv + 12); (pv + 24, pv + 36)] HP4 AOK
                (in_lib_arena10 _ _ INs));
        [cbn [blk_addr blk_size fst snd]; clear - PVA PVE; lia| cbn [blk_addr blk_size fst snd]; clear - PVA PVE; lia
        | exact MU7| exact WM7| repeat constructor; cbn [fst snd]; clear - PVP4; lia]. }
    assert (PR89 : presS F (winArmS F) m8 m9).
    { eapply (presS_store10g F st (LA ++ LBL) m m8 m9 (winArmS F) (ac_sp F + S_V_OFF + 192) (ac_sp F + S_V_OFF + 576));
        [exact HP| exact AOK| clear; unfold S_V_OFF, S_DS_FRAME; lia| exact MU9| exact WM9|].
      intros a Ha. left. unfold winVS. lia. }
     
    pose proof (vw_cur _ WF8) as (_ & PC5 & _).
    assert (PCt : d_pc Dt <= d_fe Dt) by (destruct DtP as [E1 E2]; rewrite E1, E2; exact PC5).
    pose proof (vw_cur _ WF10) as (_ & PCa & _).
    pose proof (vw_cur _ WF11) as (_ & PCb & _).
    pose proof (vw_cur _ WF12) as (_ & PCc & _).
    pose proof (PA_model.vnote_d_mf true L1 Dt LL1 PCt) as MFn1.
    pose proof (PA_model.vnote_d_mf true L2 _ LL2 PCa) as MFn2.
    pose proof (PA_model.vnote_d_mf true L3 _ LL3 PCb) as MFn3.
    pose proof (PA_model.vnote_d_mf true L4 _ LL4 PCc) as MFn4.
    pose proof (mf_trans _ _ _ _ _ MF2 MF34 ltac:(vm_compute; discriminate) ltac:(vm_compute; discriminate)) as MFa.
    pose proof (mf_trans _ _ _ _ _ MFa MF4' ltac:(vm_compute; discriminate) ltac:(vm_compute; discriminate)) as MFb.
    pose proof (mf_trans _ _ _ _ _ MFb MF5' ltac:(vm_compute; discriminate) ltac:(vm_compute; discriminate)) as MFc.
    pose proof (mf_trans _ _ _ _ _ MFc MFh ltac:(vm_compute; discriminate) ltac:(vm_compute; discriminate)) as MFd.
    pose proof (mf_trans _ _ _ _ _ MFd MFn1 ltac:(vm_compute; discriminate) ltac:(vm_compute; discriminate)) as MFe.
    pose proof (mf_trans _ _ _ _ _ MFe MFn2 ltac:(vm_compute; discriminate) ltac:(vm_compute; discriminate)) as MFf.
    pose proof (mf_trans _ _ _ _ _ MFf MFn3 ltac:(vm_compute; discriminate) ltac:(vm_compute; discriminate)) as MFg.
    pose proof (mf_trans _ _ _ _ _ MFg MFn4 ltac:(vm_compute; discriminate) ltac:(vm_compute; discriminate)) as MFi.
     
    assert (LOC13 : GzLocaleP.LOCALE_OK psegsS m13 (Z_to_bv 64 RATP)).
    { apply (LocalePresS.LOCALE_OK_presS F _ _ _ PR13). apply (LocalePresS.LOCALE_OK_presS F _ _ _ PR12). apply (LocalePresS.LOCALE_OK_presS F _ _ _ PR11). apply (LocalePresS.LOCALE_OK_presS F _ _ _ PR10). apply (LocalePresS.LOCALE_OK_presS F _ _ _ PR89). apply (LocalePresS.LOCALE_OK_presS F _ _ _ PR78). apply (LocalePresS.LOCALE_OK_presS F _ _ _ PR67). apply (LocalePresS.LOCALE_OK_presS F _ _ _ PR56). apply (LocalePresS.LOCALE_OK_presS F _ _ _ PR45). apply (LocalePresS.LOCALE_OK_presS F _ _ _ PR34). apply (LocalePresS.LOCALE_OK_presS F _ _ _ PRA).
      exact LOC0. }
     
    try unfold wz.
    apply PA_fr_lib.implM_prefix'.
    eapply (dw_s9 _ SPD (ac_sp F + S_V_OFF) (A2 + 16) (zlength (zr_output zr)) m13 FR13 fc13);
      [clear - Z1 Z4 AH; lia| exact MEMI13| unfold S_DP_STATICS; exact SO13|].
    apply evt_done.
    eapply implMD_bind.
    { assert (KDP : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites.keep_siteOS.KEEP_DEPTH_S <= ARM_STACK_S) by (vm_compute; discriminate).
      eapply (KEEP KILL HPUT KEEPFILE LR_FRAME F SPD (CB 232 loc7 :: map C8 sv) _ st13 m13 _ LA13 LBL13 K_ZBUF (zr_output zr) (A2 + 16)
                (pp2, A2, 16400) slot (zr_strm zr) ds' (Z.lor hnv DEF_USED) pv);
        [ exact AOK | exact MNL13 | exact LR13 | exact FRc13
        | cbn [cells_size csize]; rewrite cs_mapC8_10, LSV; clear - A16; unfold SPD, S_DS_FRAME in *; lia
        | clear - A16; unfold SPD, S_DS_FRAME in *; lia
        | unfold SPD; lia
        | clear - ALS KDP; unfold ARM_STACK_S in *; lia
        | exact DI13
        | exact PC13
        | right; reflexivity
        | exact OUTB
        | clear - OUTR CAPR; lia
        | exact OUT13
        | exact IN2L13
        | cbn [blk_addr blk_size fst snd]; lia
        | cbn [blk_addr blk_size fst snd]; clear - OUTR CAPR; lia
        | unfold S_DP_RET_KEEP; rewrite unsigned_lit by (cbn; lia); cbn; reflexivity
        | exact FC13
        | exact SLT
        | rewrite !VDH; exact NTHT'
        | exact (PV11 _ PWS9')
        | exact LOC13
        | (pose proof (mf_alloc_n _ _ _ MFi) as AN; clear - AN RM2;
           try unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseM.GZCLOSE_TICKS_S in *; try unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpec.GZCLOSE_TICKS_S in *;
           unfold ARM_TICKS_MAX in *; lia) ]. }
    cbv beta. intros [] d14 st14 ms14 PO14.
    destruct PO14 as (ra14 & t0e & t1e & t2e & a0e & a1e & a2e & a3e & a4e & a5e & a6e & a7e & t3e & t4e & t5e & t6e
                      & FR14 & fc14 & m14 & c14 & -> & FC14 & MC14 & FRc14 & PR14 & DI14 & MF14 & CUR14 & CLR14).
    cbn [snd] in MC14, DI14, MF14, CLR14.
     
    destruct CUR14 as (ni14 & ai14 & no14 & ao14 & CUR14'). unfold zs_curwR in CUR14'.
    destruct CUR14' as (CN14 & CA14 & CO14 & CC14).
    change AddrPS.o_z_stream__next_in with 0 in CN14. rewrite Z.add_0_r in CN14.
    change AddrPS.o_z_stream__avail_in with 8 in CA14. change AddrPS.o_z_stream__next_out with 24 in CO14.
    change AddrPS.o_z_stream__avail_out with 32 in CC14.
    pose proof MC14 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI14 & _ & _).
    apply implMD_ret.
    rewrite (ret_pc_even S_DP_RET_KEEP) by (unfold S_DP_RET_KEEP; cbn; lia).
    try unfold wz.
    eapply (dw_s10 _ SPD (ac_sp F + S_V_OFF) (zr_rc zr) pv _ _ _ _ m14 FR14 fc14);
      [ clear - AL ALO ALS A16 AAB AB47; unfold SPD, S_DS_FRAME, ARM_STACK_S in *; lia
      | clear - AL ALO ALS A16 AAB AB47; unfold SPD, S_V_OFF, S_DS_FRAME, ARM_STACK_S, S_TR_FRAME in *; lia
      | clear - PVP4; lia
      | clear - PVT4 AH; lia
      | exact RCR
      | exact MEMI14
      | exact CN14 | exact CA14 | exact CO14 | exact CC14 | ].
    intros m15 y10 y19 MU15 WM15 MI15 D0 D8 D24 D32.
    assert (MU15' : munch [(pv, pv + 8); (pv + 8, pv + 12); (pv + 24, pv + 32); (pv + 32, pv + 36)] m14 m15).
    { eapply munch_weaken; [| exact MU15]. intros x Hx. cbn [outside] in *. lia. }
    assert (ZC15 : zs_curwR m15 pv (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 0)).
    { unfold zs_curwR. change AddrPS.o_z_stream__next_in with 0. rewrite Z.add_0_r.
      change AddrPS.o_z_stream__avail_in with 8. change AddrPS.o_z_stream__next_out with 24.
      change AddrPS.o_z_stream__avail_out with 32. exact (conj D0 (conj D8 (conj D24 D32))). }
    destruct (CLR14 m15 MU15' WM15 MI15 ZC15) as (MC15 & PR1315).
     
    assert (FR15 : rw_cells psegsS m15 SPD (CB 232 loc7 :: map C8 sv)).
    { eapply rw_cells_transport; [exact FRc14| exact MU15| exact WM15|]. cbn [cells_size csize]. rewrite cs_mapC8_10, LSV. cbn.
      clear - PVP4 PVT4 AL ALO ALS A16 AAB AB47. unfold SPD, S_V_OFF, S_DS_FRAME, ARM_STACK_S, S_TR_FRAME in *. lia. }
    pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) FR15) as [LO15 SV15]. cbn [cells_size csize Nat.add] in SV15.
    replace (SPD + Z.of_nat 232) with (SPD + S_DS_SAVES_OFF) in SV15 by (unfold S_DS_SAVES_OFF; lia).
    assert (PRall : presS F (winArmS F) m m15).
    { eapply PA_fr_lib.presS_trans; [exact PRA|].
      eapply PA_fr_lib.presS_trans; [eapply presS_mono10; [exact WV| exact PR34]|].
      eapply PA_fr_lib.presS_trans; [exact PR45|].
      eapply PA_fr_lib.presS_trans; [exact PR56|].
      eapply PA_fr_lib.presS_trans; [eapply presS_mono10; [exact WV| exact PR67]|].
      eapply PA_fr_lib.presS_trans; [eapply (presS_mono10 F (fun _ : Z => False)); [intros a X; destruct X| exact PR78]|].
      eapply PA_fr_lib.presS_trans; [exact PR89|].
      eapply PA_fr_lib.presS_trans; [eapply presS_mono10; [exact WV| exact PR10]|].
      eapply PA_fr_lib.presS_trans; [eapply presS_mono10; [exact WV| exact PR11]|].
      eapply PA_fr_lib.presS_trans; [eapply presS_mono10; [exact WV| exact PR12]|].
      eapply PA_fr_lib.presS_trans; [eapply presS_mono10; [exact WV| exact PR13]|].
      eapply presS_mono10; [exact WV| exact PR1315]. }
    pose proof (mf_trans _ _ _ _ _ MFi MF14 ltac:(vm_compute; discriminate) ltac:(vm_compute; discriminate)) as MFall.
    pose proof (mf_arm_frame _ _ _ MFall ltac:(vm_compute; discriminate)) as AF14.
     
    apply evt_done.
    unfold arm_postS. cbv beta iota.
    do 30 eexists. eexists.
    split; [rewrite <- S10_EXIT_depi; unfold wz; reflexivity|].
    split; [exact FC14|].
    split; [destruct ((zr_rc zr =? Z_OK) || (zr_rc zr =? Z_STREAM_END)); cbv [DSL_OK DSL_LIBERR]; lia|].
    split; [eexists; exact MC15|].
    split; [exact SV15|].
    split; [exact LO15|].
    split; [exact PRall|].
    exact AF14.
  Qed.

   
  Lemma defpush10_keep_entry :
    forall (F : actxS),
    forall (d : dstate bptr zt zobj),
    forall (st : PState),
    forall (s8 s9 s10 s11 : bv 64),
    forall (sv : list (bv 64)),
    forall (m : forall _ : bv 64, option (bv 8)),
    forall (AOK : sactx_ok F),
    forall (c : vmc),
    forall (LSV : eq (Datatypes.length sv) 13%nat),
    let SPD : Z := Z.sub (ac_sp F) S_DS_FRAME in
    forall (LA LBL : list block),
    forall (V : VAT psegsS m (Z.add (ac_sp F) S_V_OFF) c),
    forall (HP : RHEAP st (app (ac_lb F) (app LA LBL)) m),
    forall (A16 : eq (Z.modulo (ac_sp F) 16) 0),
    forall (ALO : Z.le ATOP (ac_lo F)),
    forall (ALS : Z.le (Z.add (ac_lo F) ARM_STACK_S) SPD),
    forall (AAB : Z.le (Z.add (ac_sp F) S_TR_FRAME) (ac_ab F)),
    forall (AB47 : Z.le (ac_ab F) (Z.pow 2 47)),
    forall (RM3 : Z.lt (Z.add (d_out_bytes d) ARM_OUT_MAX) (Z.pow 2 62)),
    forall (lo1 hi1 : list (bv 8)),
    forall (slot : N),
    forall (hnv : Z),
    forall (d2 : dstate bptr zt zobj),
    forall (st2 : PState),
    forall (m2 : forall _ : bv 64, option (bv 8)),
    forall (pv : Z),
    forall (MF2 : mf (Z.add 6 GzCloseM.GZCLOSE_TICKS_S) d d2),
    forall (SLT : N.lt slot 16),
    forall (A2 : Z),
    forall (Z1 : Z.lt 0 A2),
    forall (Z2 : eq (Z.modulo A2 16) 0),
    forall (Z3 : Z.le 0 16400),
    forall (Z4 : Z.le (Z.add A2 16400) ATOP),
    forall (Z5 : or (Z.le (Z.add A2 16400) AddrPS.img_lo) (Z.le AddrPS.img_hi A2)),
    forall (PRA : presS F (winArmS F) m m2),
    forall (inb : list Z),
    forall (d3 : dstate bptr zt zobj),
    forall (m4 : forall _ : bv 64, option (bv 8)),
    forall (c4 : vmc),
    forall (K34 : PA_model.dkeep d2 d3),
    forall (MF34 : mf 0 d2 d3),
    forall (PR34 : presS F (winVS F) m2 m4),
    forall (LA4 LBL4 : list block),
    forall (HP4 : RHEAP st2 (app (ac_lb F) (app LA4 LBL4)) m4),
    forall (PVP4 : Z.lt 0 pv),
    forall (PVT4 : Z.le (Z.add pv 112) ATOP),
    forall (m5 : forall _ : bv 64, option (bv 8)),
    forall (MU5 : munch (cons (pair (Z.add (Z.add (ac_sp F) S_V_OFF) 16) (Z.add (Z.add (ac_sp F) S_V_OFF) 24)) nil) m4 m5),
    forall (WM5 : wmono psegsS m4 m5),
    forall (u16p u16v : Z),
    forall (d4 : dstate bptr zt zobj),
    forall (KbO : eq (d_out_bytes d4) (d_out_bytes d3)),
    forall (m6 : forall _ : bv 64, option (bv 8)),
    forall (MU6 : munch (cons (pair (Z.add (Z.add (ac_sp F) S_V_OFF) 16) (Z.add (Z.add (ac_sp F) S_V_OFF) 24)) nil) m5 m6),
    forall (WM6 : wmono psegsS m5 m6),
    forall (pc6 : Z),
    forall (d5 : dstate bptr zt zobj),
    forall (fl8 : Z),
    forall (K5O : eq (d_out_bytes d5) (d_out_bytes d4)),
    forall (CAPR : and (Z.le 0 (Z.modulo u16v 16385)) (Z.lt (Z.modulo u16v 16385) 16385)),
    forall (sp1 : bptr),
    forall (SA St : Z),
    forall (INs : In (pair (pair sp1 SA) St) (lib_arena LA4)),
    forall (PVA : eq pv (Z.add SA 16)),
    forall (PVE : Z.le (Z.add pv 112) (Z.add SA St)),
    forall (m7 : forall _ : bv 64, option (bv 8)),
    forall (MU7 : munch (cons (pair pv (Z.add pv 12)) (cons (pair (Z.add pv 24) (Z.add pv 36)) nil)) m6 m7),
    forall (WM7 : wmono psegsS m6 m7),
    forall (loc7 : list (bv 8)),
    forall (ds' : deflate_state),
    forall (zr : ZRet),
    forall (MF4' : mf 0 d3 d4),
    forall (MF5' : mf 0 d4 d5),
    forall (m8 : forall _ : bv 64, option (bv 8)),
    forall (RCR : and (Z.le (Z.opp (Z.pow 2 31)) (zr_rc zr)) (Z.lt (zr_rc zr) (Z.pow 2 31))),
    forall (OUTR : and (Z.le 0 (zlength (zr_output zr))) (Z.le (zlength (zr_output zr)) (Z.modulo u16v 16385))),
    forall (OUTB : Forall (fun b : Z => and (Z.le 0 b) (Z.lt b 256)) (zr_output zr)),
    forall (e'' : handle zobj),
    forall (Dt : dstate bptr zt zobj),
    forall (PR78 : presS F (fun _ : Z => False) m7 m8),
    forall (WF8 : vm_wf d5),
    forall (c9 : vmc),
    forall (m9 : forall _ : bv 64, option (bv 8)),
    forall (MU9 : munch (cons (pair (Z.add (Z.add (ac_sp F) S_V_OFF) 192) (Z.add (Z.add (ac_sp F) S_V_OFF) 576)) nil) m8 m9),
    forall (WM9 : wmono psegsS m8 m9),
    forall (DIt : dinv Dt),
    forall (PWS9' : eq (pws c9) (pws (set_pc c4 pc6))),
    forall (m10 : forall _ : bv 64, option (bv 8)),
    forall (PR10 : presS F (winVS F) m9 m10),
    forall (SO10 : rw_cells psegsS m10 (Z.add PDSL_STATICS 16) (cons (C8 (Z_to_bv 64 (Z.add A2 16))) nil)),
    forall (WF10 : vm_wf (PA_model.vnote_d true (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl)))))))))))) Dt)),
    forall (NTHT' : eq (nthN slot (d_h Dt) h_empty) {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := Z.lor hnv DEF_USED |}),
    forall (DtO : eq (d_out_bytes Dt) (d_out_bytes d5)),
    forall (DtP : and (eq (d_pc Dt) (d_pc d5)) (eq (d_fe Dt) (d_fe d5))),
    forall (MFh : mf 0 d5 Dt),
    forall (OUT10 : bytes_at psegsS m10 (Z.add A2 16) (to_bytes (zr_output zr))),
    forall (m11 : forall _ : bv 64, option (bv 8)),
    forall (PR11 : presS F (winVS F) m10 m11),
    forall (MU11 : munch (noteW_GS F SPD) m10 m11),
    forall (WM11 : wmono psegsS m10 m11),
    forall (VDH : forall (l : list Z) (D : dstate bptr zt zobj), eq (d_h (PA_model.vnote_d true l D)) (d_h D)),
    forall (PV11 : forall (cc : vmc) (_ : eq (pws cc) (pws (set_pc c4 pc6))), eq (nthN slot (pws cc) 0) pv),
    forall (WF11 : vm_wf (PA_model.vnote_d true (firstn 239 (report_line (s "def_push") (zr_rc zr) (zr_output zr))) (PA_model.vnote_d true (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl)))))))))))) Dt))),
    forall (FL : forall x : list Z, Z.le (zlength (firstn 239 x)) 239),
    forall (m12 : forall _ : bv 64, option (bv 8)),
    forall (PR12 : presS F (winVS F) m11 m12),
    forall (MU12 : munch (noteW_GS F SPD) m11 m12),
    forall (WM12 : wmono psegsS m11 m12),
    forall (WF12 : vm_wf (PA_model.vnote_d true (app (s "  tin=") (app (udecZ (zs_total_in (zr_strm zr))) (app (s " tout=") (app (udecZ (zs_total_out (zr_strm zr))) (app (s " adler=") (app (hex8 (zs_adler (zr_strm zr))) (app (s " dtype=") (app (sdecZ (zs_data_type (zr_strm zr))) nl)))))))) (PA_model.vnote_d true (firstn 239 (report_line (s "def_push") (zr_rc zr) (zr_output zr))) (PA_model.vnote_d true (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl)))))))))))) Dt)))),
    forall (st13 : PState),
    forall (w0d w1d w2d w3d w4d w5d w6d w7d w8d w9d w10d w11d w12d w13d w14d : bv 64),
    forall (FR13 : bvmap 5 (bv 64)),
    forall (fc13 : bv 32),
    forall (m13 : forall _ : bv 64, option (bv 8)),
    forall (FC13 : frm0 fc13),
    forall (MC13 : MemInvSc librep hp F (PA_model.vnote_d true (nm_linePS (zr_strm zr)) (PA_model.vnote_d true (app (s "  tin=") (app (udecZ (zs_total_in (zr_strm zr))) (app (s " tout=") (app (udecZ (zs_total_out (zr_strm zr))) (app (s " adler=") (app (hex8 (zs_adler (zr_strm zr))) (app (s " dtype=") (app (sdecZ (zs_data_type (zr_strm zr))) nl)))))))) (PA_model.vnote_d true (firstn 239 (report_line (s "def_push") (zr_rc zr) (zr_output zr))) (PA_model.vnote_d true (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl)))))))))))) Dt)))) st13 m13 (P_vnote.vnote_vmc_f true (nm_linePS (zr_strm zr)) (P_vnote.vnote_vmc_f true (app (s "  tin=") (app (udecZ (zs_total_in (zr_strm zr))) (app (s " tout=") (app (udecZ (zs_total_out (zr_strm zr))) (app (s " adler=") (app (hex8 (zs_adler (zr_strm zr))) (app (s " dtype=") (app (sdecZ (zs_data_type (zr_strm zr))) nl)))))))) (P_vnote.vnote_vmc_f true (firstn 239 (report_line (s "def_push") (zr_rc zr) (zr_output zr))) (P_vnote.vnote_vmc_f true (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl)))))))))))) c9 (zlength (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl))))))))))))) (P_vnote.vnote_emitted c9 (zlength (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl))))))))))))))) (zlength (firstn 239 (report_line (s "def_push") (zr_rc zr) (zr_output zr)))) (P_vnote.vnote_emitted (P_vnote.vnote_vmc_f true (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl)))))))))))) c9 (zlength (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl))))))))))))) (P_vnote.vnote_emitted c9 (zlength (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl))))))))))))))) (zlength (firstn 239 (report_line (s "def_push") (zr_rc zr) (zr_output zr)))))) (zlength (app (s "  tin=") (app (udecZ (zs_total_in (zr_strm zr))) (app (s " tout=") (app (udecZ (zs_total_out (zr_strm zr))) (app (s " adler=") (app (hex8 (zs_adler (zr_strm zr))) (app (s " dtype=") (app (sdecZ (zs_data_type (zr_strm zr))) nl))))))))) (P_vnote.vnote_emitted (P_vnote.vnote_vmc_f true (firstn 239 (report_line (s "def_push") (zr_rc zr) (zr_output zr))) (P_vnote.vnote_vmc_f true (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl)))))))))))) c9 (zlength (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl))))))))))))) (P_vnote.vnote_emitted c9 (zlength (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl))))))))))))))) (zlength (firstn 239 (report_line (s "def_push") (zr_rc zr) (zr_output zr)))) (P_vnote.vnote_emitted (P_vnote.vnote_vmc_f true (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl)))))))))))) c9 (zlength (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl))))))))))))) (P_vnote.vnote_emitted c9 (zlength (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl))))))))))))))) (zlength (firstn 239 (report_line (s "def_push") (zr_rc zr) (zr_output zr)))))) (zlength (app (s "  tin=") (app (udecZ (zs_total_in (zr_strm zr))) (app (s " tout=") (app (udecZ (zs_total_out (zr_strm zr))) (app (s " adler=") (app (hex8 (zs_adler (zr_strm zr))) (app (s " dtype=") (app (sdecZ (zs_data_type (zr_strm zr))) nl))))))))))) (zlength (nm_linePS (zr_strm zr))) (P_vnote.vnote_emitted (P_vnote.vnote_vmc_f true (app (s "  tin=") (app (udecZ (zs_total_in (zr_strm zr))) (app (s " tout=") (app (udecZ (zs_total_out (zr_strm zr))) (app (s " adler=") (app (hex8 (zs_adler (zr_strm zr))) (app (s " dtype=") (app (sdecZ (zs_data_type (zr_strm zr))) nl)))))))) (P_vnote.vnote_vmc_f true (firstn 239 (report_line (s "def_push") (zr_rc zr) (zr_output zr))) (P_vnote.vnote_vmc_f true (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl)))))))))))) c9 (zlength (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl))))))))))))) (P_vnote.vnote_emitted c9 (zlength (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl))))))))))))))) (zlength (firstn 239 (report_line (s "def_push") (zr_rc zr) (zr_output zr)))) (P_vnote.vnote_emitted (P_vnote.vnote_vmc_f true (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl)))))))))))) c9 (zlength (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl))))))))))))) (P_vnote.vnote_emitted c9 (zlength (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl))))))))))))))) (zlength (firstn 239 (report_line (s "def_push") (zr_rc zr) (zr_output zr)))))) (zlength (app (s "  tin=") (app (udecZ (zs_total_in (zr_strm zr))) (app (s " tout=") (app (udecZ (zs_total_out (zr_strm zr))) (app (s " adler=") (app (hex8 (zs_adler (zr_strm zr))) (app (s " dtype=") (app (sdecZ (zs_data_type (zr_strm zr))) nl))))))))) (P_vnote.vnote_emitted (P_vnote.vnote_vmc_f true (firstn 239 (report_line (s "def_push") (zr_rc zr) (zr_output zr))) (P_vnote.vnote_vmc_f true (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl)))))))))))) c9 (zlength (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl))))))))))))) (P_vnote.vnote_emitted c9 (zlength (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl))))))))))))))) (zlength (firstn 239 (report_line (s "def_push") (zr_rc zr) (zr_output zr)))) (P_vnote.vnote_emitted (P_vnote.vnote_vmc_f true (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl)))))))))))) c9 (zlength (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl))))))))))))) (P_vnote.vnote_emitted c9 (zlength (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl))))))))))))))) (zlength (firstn 239 (report_line (s "def_push") (zr_rc zr) (zr_output zr)))))) (zlength (app (s "  tin=") (app (udecZ (zs_total_in (zr_strm zr))) (app (s " tout=") (app (udecZ (zs_total_out (zr_strm zr))) (app (s " adler=") (app (hex8 (zs_adler (zr_strm zr))) (app (s " dtype=") (app (sdecZ (zs_data_type (zr_strm zr))) nl))))))))))) (zlength (nm_linePS (zr_strm zr)))))),
    forall (FRc13 : rw_cells psegsS m13 SPD (cons (CB 232 loc7) (map C8 sv))),
    forall (PR13 : presS F (winVS F) m12 m13),
    forall (MU13 : munch (noteW_GS F SPD) m12 m13),
    forall (WM13 : wmono psegsS m12 m13),
    forall (LOC0 : GzLocaleP.LOCALE_OK psegsS m (Z_to_bv 64 RATP)),
    forall (RM2 : d_alloc_n d + ARM_TICKS_MAX < 2^31),
    implM psegsS (bindD (ZArmsD.keepD raw_malloc raw_free K_ZBUF (zr_output zr)) (fun _ : unit => ret (if orb (Z.eqb (zr_rc zr) Z_OK) (Z.eqb (zr_rc zr) Z_STREAM_END) then DSL_OK else DSL_LIBERR)) (PA_model.vnote_d true (nm_linePS (zr_strm zr)) (PA_model.vnote_d true (app (s "  tin=") (app (udecZ (zs_total_in (zr_strm zr))) (app (s " tout=") (app (udecZ (zs_total_out (zr_strm zr))) (app (s " adler=") (app (hex8 (zs_adler (zr_strm zr))) (app (s " dtype=") (app (sdecZ (zs_data_type (zr_strm zr))) nl)))))))) (PA_model.vnote_d true (firstn 239 (report_line (s "def_push") (zr_rc zr) (zr_output zr))) (PA_model.vnote_d true (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl)))))))))))) Dt))))) st13 (arm_postS librep hp F 10 d m sv (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) (MS (mkR (Z_to_bv 64 S_DP_RET_NMSG) (wz SPD) (wz (ac_gp F)) (wz RATP) w0d w1d w2d (Z_to_bv 64 (Z.add (ac_sp F) S_V_OFF)) (Z_to_bv 64 (zlength inb)) w3d w4d w5d w6d w7d w8d w9d w10d (Z_to_bv 64 pv) (Z_to_bv 64 (zr_rc zr)) (Z_to_bv 64 (Z.modulo u16v 16385)) (Z_to_bv 64 (Z.modulo fl8 7)) (Z_to_bv 64 (zlength (zr_output zr))) (Z_to_bv 64 S_DP_STATICS) s8 s9 s10 s11 w11d w12d w13d w14d) FR13 (ret_pc (Z_to_bv 64 S_DP_RET_NMSG)) fc13 None m13 (seg_rom psegsS)).
  Proof using HPUT KEEP KEEPFILE KILL LR_FRAME.
    intros F d st s8 s9 s10 s11 sv m AOK c LSV SPD LA LBL V HP A16 ALO ALS AAB AB47 RM3 lo1 hi1 slot hnv d2 st2 m2 pv MF2 SLT A2 Z1 Z2 Z3 Z4 Z5 PRA inb d3 m4 c4 K34 MF34 PR34 LA4 LBL4 HP4 PVP4 PVT4 m5 MU5 WM5 u16p u16v d4 KbO m6 MU6 WM6 pc6 d5 fl8 K5O CAPR sp1 SA St INs PVA PVE m7 MU7 WM7 loc7 ds' zr MF4' MF5' m8 RCR OUTR OUTB e'' Dt PR78 WF8 c9 m9 MU9 WM9 DIt PWS9' m10 PR10 SO10 WF10 NTHT' DtO DtP MFh OUT10 m11 PR11 MU11 WM11 VDH PV11 WF11 FL m12 PR12 MU12 WM12 WF12 st13 w0d w1d w2d w3d w4d w5d w6d w7d w8d w9d w10d w11d w12d w13d w14d FR13 fc13 m13 FC13 MC13 FRc13 PR13 MU13 WM13 LOC0 RM2.
    try clear AL AH.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    rewrite (ret_pc_even S_DP_RET_NMSG) by (unfold S_DP_RET_NMSG; cbn; lia).
     
    exact (defpush10_keep_tail F d st s8 s9 s10 s11 sv m AOK c LSV LA LBL V HP A16 ALO ALS AAB AB47 RM3 lo1 hi1 slot hnv d2 st2 m2 pv MF2 SLT A2 Z1 Z2 Z3 Z4 Z5 PRA inb d3 m4 c4 K34 MF34 PR34 LA4 LBL4 HP4 PVP4 PVT4 m5 MU5 WM5 u16p u16v d4 KbO m6 MU6 WM6 pc6 d5 fl8 K5O CAPR sp1 SA St INs PVA PVE m7 MU7 WM7 loc7 ds' zr MF4' MF5' m8 RCR OUTR OUTB e'' Dt PR78 WF8 c9 m9 MU9 WM9 DIt PWS9' m10 PR10 SO10 WF10 OUT10 m11 PR11 MU11 WM11 VDH PV11 WF11 FL m12 PR12 MU12 WM12 WF12 st13 w0d w1d w2d w3d w4d w5d w6d w7d w8d w9d w10d w11d w12d w13d w14d FR13 fc13 m13 FC13 MC13 FRc13 PR13 MU13 WM13 NTHT' DtO DtP MFh LOC0 RM2).
     
  Qed.

   
   
  Lemma defpush10_msgpost_tail :
    forall (F : actxS),
    forall (d : dstate bptr zt zobj),
    forall (st : PState),
    forall (s8 s9 s10 s11 : bv 64),
    forall (sv : list (bv 64)),
    forall (m : forall _ : bv 64, option (bv 8)),
    forall (AOK : sactx_ok F),
    forall (c : vmc),
    forall (LSV : eq (Datatypes.length sv) 13%nat),
    let SPD : Z := Z.sub (ac_sp F) S_DS_FRAME in
    forall (LA LBL : list block),
    forall (V : VAT psegsS m (Z.add (ac_sp F) S_V_OFF) c),
    forall (HP : RHEAP st (app (ac_lb F) (app LA LBL)) m),
    forall (A16 : eq (Z.modulo (ac_sp F) 16) 0),
    forall (ALO : Z.le ATOP (ac_lo F)),
    forall (ALS : Z.le (Z.add (ac_lo F) ARM_STACK_S) SPD),
    forall (AAB : Z.le (Z.add (ac_sp F) S_TR_FRAME) (ac_ab F)),
    forall (AB47 : Z.le (ac_ab F) (Z.pow 2 47)),
    forall (RM3 : Z.lt (Z.add (d_out_bytes d) ARM_OUT_MAX) (Z.pow 2 62)),
    forall (lo1 hi1 : list (bv 8)),
    forall (slot : N),
    forall (hnv : Z),
    forall (d2 : dstate bptr zt zobj),
    forall (st2 : PState),
    forall (m2 : forall _ : bv 64, option (bv 8)),
    forall (pv : Z),
    forall (MF2 : mf (Z.add 6 GzCloseM.GZCLOSE_TICKS_S) d d2),
    forall (SLT : N.lt slot 16),
    forall (A2 : Z),
    forall (Z1 : Z.lt 0 A2),
    forall (Z2 : eq (Z.modulo A2 16) 0),
    forall (Z3 : Z.le 0 16400),
    forall (Z4 : Z.le (Z.add A2 16400) ATOP),
    forall (Z5 : or (Z.le (Z.add A2 16400) AddrPS.img_lo) (Z.le AddrPS.img_hi A2)),
    forall (PRA : presS F (winArmS F) m m2),
    forall (inb : list Z),
    forall (d3 : dstate bptr zt zobj),
    forall (m4 : forall _ : bv 64, option (bv 8)),
    forall (c4 : vmc),
    forall (K34 : PA_model.dkeep d2 d3),
    forall (MF34 : mf 0 d2 d3),
    forall (PR34 : presS F (winVS F) m2 m4),
    forall (LA4 LBL4 : list block),
    forall (HP4 : RHEAP st2 (app (ac_lb F) (app LA4 LBL4)) m4),
    forall (PVP4 : Z.lt 0 pv),
    forall (PVT4 : Z.le (Z.add pv 112) ATOP),
    forall (m5 : forall _ : bv 64, option (bv 8)),
    forall (MU5 : munch (cons (pair (Z.add (Z.add (ac_sp F) S_V_OFF) 16) (Z.add (Z.add (ac_sp F) S_V_OFF) 24)) nil) m4 m5),
    forall (WM5 : wmono psegsS m4 m5),
    forall (u16p u16v : Z),
    forall (d4 : dstate bptr zt zobj),
    forall (KbO : eq (d_out_bytes d4) (d_out_bytes d3)),
    forall (m6 : forall _ : bv 64, option (bv 8)),
    forall (MU6 : munch (cons (pair (Z.add (Z.add (ac_sp F) S_V_OFF) 16) (Z.add (Z.add (ac_sp F) S_V_OFF) 24)) nil) m5 m6),
    forall (WM6 : wmono psegsS m5 m6),
    forall (pc6 : Z),
    forall (d5 : dstate bptr zt zobj),
    forall (fl8 : Z),
    forall (K5O : eq (d_out_bytes d5) (d_out_bytes d4)),
    forall (CAPR : and (Z.le 0 (Z.modulo u16v 16385)) (Z.lt (Z.modulo u16v 16385) 16385)),
    forall (sp1 : bptr),
    forall (SA St : Z),
    forall (INs : In (pair (pair sp1 SA) St) (lib_arena LA4)),
    forall (PVA : eq pv (Z.add SA 16)),
    forall (PVE : Z.le (Z.add pv 112) (Z.add SA St)),
    forall (m7 : forall _ : bv 64, option (bv 8)),
    forall (MU7 : munch (cons (pair pv (Z.add pv 12)) (cons (pair (Z.add pv 24) (Z.add pv 36)) nil)) m6 m7),
    forall (WM7 : wmono psegsS m6 m7),
    forall (loc7 : list (bv 8)),
    forall (ds' : deflate_state),
    forall (zr : ZRet),
    forall (MF4' : mf 0 d3 d4),
    forall (MF5' : mf 0 d4 d5),
    forall (m8 : forall _ : bv 64, option (bv 8)),
    forall (RCR : and (Z.le (Z.opp (Z.pow 2 31)) (zr_rc zr)) (Z.lt (zr_rc zr) (Z.pow 2 31))),
    forall (OUTR : and (Z.le 0 (zlength (zr_output zr))) (Z.le (zlength (zr_output zr)) (Z.modulo u16v 16385))),
    forall (OUTB : Forall (fun b : Z => and (Z.le 0 b) (Z.lt b 256)) (zr_output zr)),
    forall (e'' : handle zobj),
    forall (Dt : dstate bptr zt zobj),
    forall (PR78 : presS F (fun _ : Z => False) m7 m8),
    forall (WF8 : vm_wf d5),
    forall (c9 : vmc),
    forall (m9 : forall _ : bv 64, option (bv 8)),
    forall (MU9 : munch (cons (pair (Z.add (Z.add (ac_sp F) S_V_OFF) 192) (Z.add (Z.add (ac_sp F) S_V_OFF) 576)) nil) m8 m9),
    forall (WM9 : wmono psegsS m8 m9),
    forall (DIt : dinv Dt),
    forall (PWS9' : eq (pws c9) (pws (set_pc c4 pc6))),
    forall (m10 : forall _ : bv 64, option (bv 8)),
    forall (PR10 : presS F (winVS F) m9 m10),
    forall (SO10 : rw_cells psegsS m10 (Z.add PDSL_STATICS 16) (cons (C8 (Z_to_bv 64 (Z.add A2 16))) nil)),
    forall (WF10 : vm_wf (PA_model.vnote_d true (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl)))))))))))) Dt)),
    forall (NTHT' : eq (nthN slot (d_h Dt) h_empty) {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := Z.lor hnv DEF_USED |}),
    forall (DtO : eq (d_out_bytes Dt) (d_out_bytes d5)),
    forall (DtP : and (eq (d_pc Dt) (d_pc d5)) (eq (d_fe Dt) (d_fe d5))),
    forall (MFh : mf 0 d5 Dt),
    forall (OUT10 : bytes_at psegsS m10 (Z.add A2 16) (to_bytes (zr_output zr))),
    forall (m11 : forall _ : bv 64, option (bv 8)),
    forall (PR11 : presS F (winVS F) m10 m11),
    forall (MU11 : munch (noteW_GS F SPD) m10 m11),
    forall (WM11 : wmono psegsS m10 m11),
    forall (VDH : forall (l : list Z) (D : dstate bptr zt zobj), eq (d_h (PA_model.vnote_d true l D)) (d_h D)),
    forall (PV11 : forall (cc : vmc) (_ : eq (pws cc) (pws (set_pc c4 pc6))), eq (nthN slot (pws cc) 0) pv),
    forall (WF11 : vm_wf (PA_model.vnote_d true (firstn 239 (report_line (s "def_push") (zr_rc zr) (zr_output zr))) (PA_model.vnote_d true (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl)))))))))))) Dt))),
    forall (FL : forall x : list Z, Z.le (zlength (firstn 239 x)) 239),
    forall (m12 : forall _ : bv 64, option (bv 8)),
    forall (PR12 : presS F (winVS F) m11 m12),
    forall (MU12 : munch (noteW_GS F SPD) m11 m12),
    forall (WM12 : wmono psegsS m11 m12),
    forall (WF12 : vm_wf (PA_model.vnote_d true (app (s "  tin=") (app (udecZ (zs_total_in (zr_strm zr))) (app (s " tout=") (app (udecZ (zs_total_out (zr_strm zr))) (app (s " adler=") (app (hex8 (zs_adler (zr_strm zr))) (app (s " dtype=") (app (sdecZ (zs_data_type (zr_strm zr))) nl)))))))) (PA_model.vnote_d true (firstn 239 (report_line (s "def_push") (zr_rc zr) (zr_output zr))) (PA_model.vnote_d true (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl)))))))))))) Dt)))),
    forall (LOC0 : GzLocaleP.LOCALE_OK psegsS m (Z_to_bv 64 RATP)),
    forall (RM2 : d_alloc_n d + ARM_TICKS_MAX < 2^31),
    forall (a : unit) (d' : dstate bptr zt zobj) (s' : PState) (ms' : machine_state) (_ : noteG_postS librep hp F SPD (PA_model.vnote_d true (app (s "  tin=") (app (udecZ (zs_total_in (zr_strm zr))) (app (s " tout=") (app (udecZ (zs_total_out (zr_strm zr))) (app (s " adler=") (app (hex8 (zs_adler (zr_strm zr))) (app (s " dtype=") (app (sdecZ (zs_data_type (zr_strm zr))) nl)))))))) (PA_model.vnote_d true (firstn 239 (report_line (s "def_push") (zr_rc zr) (zr_output zr))) (PA_model.vnote_d true (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl)))))))))))) Dt))) (P_vnote.vnote_vmc_f true (app (s "  tin=") (app (udecZ (zs_total_in (zr_strm zr))) (app (s " tout=") (app (udecZ (zs_total_out (zr_strm zr))) (app (s " adler=") (app (hex8 (zs_adler (zr_strm zr))) (app (s " dtype=") (app (sdecZ (zs_data_type (zr_strm zr))) nl)))))))) (P_vnote.vnote_vmc_f true (firstn 239 (report_line (s "def_push") (zr_rc zr) (zr_output zr))) (P_vnote.vnote_vmc_f true (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl)))))))))))) c9 (zlength (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl))))))))))))) (P_vnote.vnote_emitted c9 (zlength (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl))))))))))))))) (zlength (firstn 239 (report_line (s "def_push") (zr_rc zr) (zr_output zr)))) (P_vnote.vnote_emitted (P_vnote.vnote_vmc_f true (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl)))))))))))) c9 (zlength (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl))))))))))))) (P_vnote.vnote_emitted c9 (zlength (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl))))))))))))))) (zlength (firstn 239 (report_line (s "def_push") (zr_rc zr) (zr_output zr)))))) (zlength (app (s "  tin=") (app (udecZ (zs_total_in (zr_strm zr))) (app (s " tout=") (app (udecZ (zs_total_out (zr_strm zr))) (app (s " adler=") (app (hex8 (zs_adler (zr_strm zr))) (app (s " dtype=") (app (sdecZ (zs_data_type (zr_strm zr))) nl))))))))) (P_vnote.vnote_emitted (P_vnote.vnote_vmc_f true (firstn 239 (report_line (s "def_push") (zr_rc zr) (zr_output zr))) (P_vnote.vnote_vmc_f true (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl)))))))))))) c9 (zlength (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl))))))))))))) (P_vnote.vnote_emitted c9 (zlength (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl))))))))))))))) (zlength (firstn 239 (report_line (s "def_push") (zr_rc zr) (zr_output zr)))) (P_vnote.vnote_emitted (P_vnote.vnote_vmc_f true (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl)))))))))))) c9 (zlength (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl))))))))))))) (P_vnote.vnote_emitted c9 (zlength (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl))))))))))))))) (zlength (firstn 239 (report_line (s "def_push") (zr_rc zr) (zr_output zr)))))) (zlength (app (s "  tin=") (app (udecZ (zs_total_in (zr_strm zr))) (app (s " tout=") (app (udecZ (zs_total_out (zr_strm zr))) (app (s " adler=") (app (hex8 (zs_adler (zr_strm zr))) (app (s " dtype=") (app (sdecZ (zs_data_type (zr_strm zr))) nl))))))))))) (nm_linePS (zr_strm zr)) m12 (cons (CB 232 loc7) (map C8 sv)) (Z_to_bv 64 S_DP_RET_NMSG) (Z_to_bv 64 (Z.add (ac_sp F) S_V_OFF)) (Z_to_bv 64 (zlength inb)) (Z_to_bv 64 pv) (Z_to_bv 64 (zr_rc zr)) (Z_to_bv 64 (Z.modulo u16v 16385)) (Z_to_bv 64 (Z.modulo fl8 7)) (Z_to_bv 64 (zlength (zr_output zr))) (Z_to_bv 64 S_DP_STATICS) s8 s9 s10 s11 (pair a d') s' ms'), implM psegsS (bindD (ZArmsD.keepD raw_malloc raw_free K_ZBUF (zr_output zr)) (fun _ : unit => ret (if orb (Z.eqb (zr_rc zr) Z_OK) (Z.eqb (zr_rc zr) Z_STREAM_END) then DSL_OK else DSL_LIBERR)) d') s' (arm_postS librep hp F 10 d m sv (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) ms'.
  Proof using HPUT KEEP KEEPFILE KILL LR_FRAME.
    intros F d st s8 s9 s10 s11 sv m AOK c LSV SPD LA LBL V HP A16 ALO ALS AAB AB47 RM3 lo1 hi1 slot hnv d2 st2 m2 pv MF2 SLT A2 Z1 Z2 Z3 Z4 Z5 PRA inb d3 m4 c4 K34 MF34 PR34 LA4 LBL4 HP4 PVP4 PVT4 m5 MU5 WM5 u16p u16v d4 KbO m6 MU6 WM6 pc6 d5 fl8 K5O CAPR sp1 SA St INs PVA PVE m7 MU7 WM7 loc7 ds' zr MF4' MF5' m8 RCR OUTR OUTB e'' Dt PR78 WF8 c9 m9 MU9 WM9 DIt PWS9' m10 PR10 SO10 WF10 NTHT' DtO DtP MFh OUT10 m11 PR11 MU11 WM11 VDH PV11 WF11 FL m12 PR12 MU12 WM12 WF12 LOC0 RM2.
    try clear AL AH.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    cbv beta. intros [] d13 st13 ms13 PO13.
    lazymatch type of WF12 with
    | vm_wf (PA_model.vnote_d true ?lc (PA_model.vnote_d true ?lr (PA_model.vnote_d true ?lp Dt))) =>
        set (Lp := lp) in *; set (Lr := lr) in *; set (Lc := lc) in *
    end.
    destruct PO13 as (w0d & w1d & w2d & w3d & w4d & w5d & w6d & w7d & w8d & w9d & w10d & w11d & w12d & w13d & w14d
                      & FR13 & fc13 & m13 & -> & FC13 & Ed13
                      & MC13 & FRc13 & PR13 & MU13 & WM13).
    cbn [snd] in Ed13. subst d13. cbn [snd] in MC13.
     
    exact (defpush10_keep_entry F d st s8 s9 s10 s11 sv m AOK c LSV LA LBL V HP A16 ALO ALS AAB AB47 RM3 lo1 hi1 slot hnv d2 st2 m2 pv MF2 SLT A2 Z1 Z2 Z3 Z4 Z5 PRA inb d3 m4 c4 K34 MF34 PR34 LA4 LBL4 HP4 PVP4 PVT4 m5 MU5 WM5 u16p u16v d4 KbO m6 MU6 WM6 pc6 d5 fl8 K5O CAPR sp1 SA St INs PVA PVE m7 MU7 WM7 loc7 ds' zr MF4' MF5' m8 RCR OUTR OUTB e'' Dt PR78 WF8 c9 m9 MU9 WM9 DIt PWS9' m10 PR10 SO10 WF10 NTHT' DtO DtP MFh OUT10 m11 PR11 MU11 WM11 VDH PV11 WF11 FL m12 PR12 MU12 WM12 WF12 st13 w0d w1d w2d w3d w4d w5d w6d w7d w8d w9d w10d w11d w12d w13d w14d FR13 fc13 m13 FC13 MC13 FRc13 PR13 MU13 WM13 LOC0 RM2).
     
  Qed.

   
   
  Lemma defpush10_msg_tail :
    forall (F : actxS),
    forall (d : dstate bptr zt zobj),
    forall (st : PState),
    forall (a1 a2 a3 a4 a5 a6 s8 s9 s10 s11 : bv 64),
    forall (sv : list (bv 64)),
    forall (m : forall _ : bv 64, option (bv 8)),
    forall (AOK : sactx_ok F),
    forall (c : vmc),
    forall (LSV : eq (Datatypes.length sv) 13%nat),
    let SPD : Z := Z.sub (ac_sp F) S_DS_FRAME in
    forall (LA LBL : list block),
    forall (V : VAT psegsS m (Z.add (ac_sp F) S_V_OFF) c),
    forall (HP : RHEAP st (app (ac_lb F) (app LA LBL)) m),
    forall (A16 : eq (Z.modulo (ac_sp F) 16) 0),
    forall (ALO : Z.le ATOP (ac_lo F)),
    forall (ALS : Z.le (Z.add (ac_lo F) ARM_STACK_S) SPD),
    forall (AAB : Z.le (Z.add (ac_sp F) S_TR_FRAME) (ac_ab F)),
    forall (AB47 : Z.le (ac_ab F) (Z.pow 2 47)),
    forall (RM3 : Z.lt (Z.add (d_out_bytes d) ARM_OUT_MAX) (Z.pow 2 62)),
    forall (lo1 hi1 : list (bv 8)),
    forall (slot : N),
    forall (hnv : Z),
    forall (d2 : dstate bptr zt zobj),
    forall (st2 : PState),
    forall (m2 : forall _ : bv 64, option (bv 8)),
    forall (pv : Z),
    forall (MF2 : mf (Z.add 6 GzCloseM.GZCLOSE_TICKS_S) d d2),
    forall (SLT : N.lt slot 16),
    forall (A2 : Z),
    forall (Z1 : Z.lt 0 A2),
    forall (Z2 : eq (Z.modulo A2 16) 0),
    forall (Z3 : Z.le 0 16400),
    forall (Z4 : Z.le (Z.add A2 16400) ATOP),
    forall (Z5 : or (Z.le (Z.add A2 16400) AddrPS.img_lo) (Z.le AddrPS.img_hi A2)),
    forall (PRA : presS F (winArmS F) m m2),
    forall (inb : list Z),
    forall (d3 : dstate bptr zt zobj),
    forall (m4 : forall _ : bv 64, option (bv 8)),
    forall (c4 : vmc),
    forall (K34 : PA_model.dkeep d2 d3),
    forall (MF34 : mf 0 d2 d3),
    forall (PR34 : presS F (winVS F) m2 m4),
    forall (LA4 LBL4 : list block),
    forall (HP4 : RHEAP st2 (app (ac_lb F) (app LA4 LBL4)) m4),
    forall (PVP4 : Z.lt 0 pv),
    forall (PVT4 : Z.le (Z.add pv 112) ATOP),
    forall (m5 : forall _ : bv 64, option (bv 8)),
    forall (MU5 : munch (cons (pair (Z.add (Z.add (ac_sp F) S_V_OFF) 16) (Z.add (Z.add (ac_sp F) S_V_OFF) 24)) nil) m4 m5),
    forall (WM5 : wmono psegsS m4 m5),
    forall (u16p u16v : Z),
    forall (d4 : dstate bptr zt zobj),
    forall (KbO : eq (d_out_bytes d4) (d_out_bytes d3)),
    forall (m6 : forall _ : bv 64, option (bv 8)),
    forall (MU6 : munch (cons (pair (Z.add (Z.add (ac_sp F) S_V_OFF) 16) (Z.add (Z.add (ac_sp F) S_V_OFF) 24)) nil) m5 m6),
    forall (WM6 : wmono psegsS m5 m6),
    forall (pc6 : Z),
    forall (d5 : dstate bptr zt zobj),
    forall (fl8 : Z),
    forall (K5O : eq (d_out_bytes d5) (d_out_bytes d4)),
    forall (CAPR : and (Z.le 0 (Z.modulo u16v 16385)) (Z.lt (Z.modulo u16v 16385) 16385)),
    forall (sp1 : bptr),
    forall (SA St : Z),
    forall (INs : In (pair (pair sp1 SA) St) (lib_arena LA4)),
    forall (PVA : eq pv (Z.add SA 16)),
    forall (PVE : Z.le (Z.add pv 112) (Z.add SA St)),
    forall (m7 : forall _ : bv 64, option (bv 8)),
    forall (MU7 : munch (cons (pair pv (Z.add pv 12)) (cons (pair (Z.add pv 24) (Z.add pv 36)) nil)) m6 m7),
    forall (WM7 : wmono psegsS m6 m7),
    forall (loc7 : list (bv 8)),
    forall (ds' : deflate_state),
    forall (zr : ZRet),
    forall (MF4' : mf 0 d3 d4),
    forall (MF5' : mf 0 d4 d5),
    forall (m8 : forall _ : bv 64, option (bv 8)),
    forall (RCR : and (Z.le (Z.opp (Z.pow 2 31)) (zr_rc zr)) (Z.lt (zr_rc zr) (Z.pow 2 31))),
    forall (OUTR : and (Z.le 0 (zlength (zr_output zr))) (Z.le (zlength (zr_output zr)) (Z.modulo u16v 16385))),
    forall (OUTB : Forall (fun b : Z => and (Z.le 0 b) (Z.lt b 256)) (zr_output zr)),
    forall (e'' : handle zobj),
    forall (Dt : dstate bptr zt zobj),
    forall (PR78 : presS F (fun _ : Z => False) m7 m8),
    forall (WF8 : vm_wf d5),
    forall (c9 : vmc),
    forall (m9 : forall _ : bv 64, option (bv 8)),
    forall (MU9 : munch (cons (pair (Z.add (Z.add (ac_sp F) S_V_OFF) 192) (Z.add (Z.add (ac_sp F) S_V_OFF) 576)) nil) m8 m9),
    forall (WM9 : wmono psegsS m8 m9),
    forall (DIt : dinv Dt),
    forall (PWS9' : eq (pws c9) (pws (set_pc c4 pc6))),
    forall (m10 : forall _ : bv 64, option (bv 8)),
    forall (PR10 : presS F (winVS F) m9 m10),
    forall (SO10 : rw_cells psegsS m10 (Z.add PDSL_STATICS 16) (cons (C8 (Z_to_bv 64 (Z.add A2 16))) nil)),
    forall (WF10 : vm_wf (PA_model.vnote_d true (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl)))))))))))) Dt)),
    forall (NTHT' : eq (nthN slot (d_h Dt) h_empty) {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := Z.lor hnv DEF_USED |}),
    forall (DtO : eq (d_out_bytes Dt) (d_out_bytes d5)),
    forall (DtP : and (eq (d_pc Dt) (d_pc d5)) (eq (d_fe Dt) (d_fe d5))),
    forall (MFh : mf 0 d5 Dt),
    forall (OUT10 : bytes_at psegsS m10 (Z.add A2 16) (to_bytes (zr_output zr))),
    forall (m11 : forall _ : bv 64, option (bv 8)),
    forall (PR11 : presS F (winVS F) m10 m11),
    forall (MU11 : munch (noteW_GS F SPD) m10 m11),
    forall (WM11 : wmono psegsS m10 m11),
    forall (VDH : forall (l : list Z) (D : dstate bptr zt zobj), eq (d_h (PA_model.vnote_d true l D)) (d_h D)),
    forall (VOBg : forall (l : list Z) (D : dstate bptr zt zobj), eq (d_out_bytes (PA_model.vnote_d true l D)) (Z.add (d_out_bytes D) (zlength l))),
    forall (PV11 : forall (cc : vmc) (_ : eq (pws cc) (pws (set_pc c4 pc6))), eq (nthN slot (pws cc) 0) pv),
    forall (WF11 : vm_wf (PA_model.vnote_d true (firstn 239 (report_line (s "def_push") (zr_rc zr) (zr_output zr))) (PA_model.vnote_d true (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl)))))))))))) Dt))),
    forall (FL : forall x : list Z, Z.le (zlength (firstn 239 x)) 239),
    forall (st12 : PState),
    forall (w0c w1c w2c w3c w4c w5c w6c w7c w8c w9c w10c w11c w12c w13c w14c : bv 64),
    forall (FR12 : bvmap 5 (bv 64)),
    forall (fc12 : bv 32),
    forall (m12 : forall _ : bv 64, option (bv 8)),
    forall (FC12 : frm0 fc12),
    forall (MC12 : MemInvSc librep hp F (PA_model.vnote_d true (app (s "  tin=") (app (udecZ (zs_total_in (zr_strm zr))) (app (s " tout=") (app (udecZ (zs_total_out (zr_strm zr))) (app (s " adler=") (app (hex8 (zs_adler (zr_strm zr))) (app (s " dtype=") (app (sdecZ (zs_data_type (zr_strm zr))) nl)))))))) (PA_model.vnote_d true (firstn 239 (report_line (s "def_push") (zr_rc zr) (zr_output zr))) (PA_model.vnote_d true (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl)))))))))))) Dt))) st12 m12 (P_vnote.vnote_vmc_f true (app (s "  tin=") (app (udecZ (zs_total_in (zr_strm zr))) (app (s " tout=") (app (udecZ (zs_total_out (zr_strm zr))) (app (s " adler=") (app (hex8 (zs_adler (zr_strm zr))) (app (s " dtype=") (app (sdecZ (zs_data_type (zr_strm zr))) nl)))))))) (P_vnote.vnote_vmc_f true (firstn 239 (report_line (s "def_push") (zr_rc zr) (zr_output zr))) (P_vnote.vnote_vmc_f true (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl)))))))))))) c9 (zlength (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl))))))))))))) (P_vnote.vnote_emitted c9 (zlength (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl))))))))))))))) (zlength (firstn 239 (report_line (s "def_push") (zr_rc zr) (zr_output zr)))) (P_vnote.vnote_emitted (P_vnote.vnote_vmc_f true (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl)))))))))))) c9 (zlength (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl))))))))))))) (P_vnote.vnote_emitted c9 (zlength (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl))))))))))))))) (zlength (firstn 239 (report_line (s "def_push") (zr_rc zr) (zr_output zr)))))) (zlength (app (s "  tin=") (app (udecZ (zs_total_in (zr_strm zr))) (app (s " tout=") (app (udecZ (zs_total_out (zr_strm zr))) (app (s " adler=") (app (hex8 (zs_adler (zr_strm zr))) (app (s " dtype=") (app (sdecZ (zs_data_type (zr_strm zr))) nl))))))))) (P_vnote.vnote_emitted (P_vnote.vnote_vmc_f true (firstn 239 (report_line (s "def_push") (zr_rc zr) (zr_output zr))) (P_vnote.vnote_vmc_f true (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl)))))))))))) c9 (zlength (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl))))))))))))) (P_vnote.vnote_emitted c9 (zlength (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl))))))))))))))) (zlength (firstn 239 (report_line (s "def_push") (zr_rc zr) (zr_output zr)))) (P_vnote.vnote_emitted (P_vnote.vnote_vmc_f true (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl)))))))))))) c9 (zlength (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl))))))))))))) (P_vnote.vnote_emitted c9 (zlength (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl))))))))))))))) (zlength (firstn 239 (report_line (s "def_push") (zr_rc zr) (zr_output zr)))))) (zlength (app (s "  tin=") (app (udecZ (zs_total_in (zr_strm zr))) (app (s " tout=") (app (udecZ (zs_total_out (zr_strm zr))) (app (s " adler=") (app (hex8 (zs_adler (zr_strm zr))) (app (s " dtype=") (app (sdecZ (zs_data_type (zr_strm zr))) nl)))))))))))),
    forall (FRc12 : rw_cells psegsS m12 SPD (cons (CB 232 loc7) (map C8 sv))),
    forall (PR12 : presS F (winVS F) m11 m12),
    forall (MU12 : munch (noteW_GS F SPD) m11 m12),
    forall (WM12 : wmono psegsS m11 m12),
    forall (LOC0 : GzLocaleP.LOCALE_OK psegsS m (Z_to_bv 64 RATP)),
    forall (RM2 : d_alloc_n d + ARM_TICKS_MAX < 2^31),
    implM psegsS (bindD (ZArmsGen.note_msg ps_so set_so_ps (zr_strm zr)) (fun _ : unit => bindD (ZArmsD.keepD raw_malloc raw_free K_ZBUF (zr_output zr)) (fun _ : unit => ret (if orb (Z.eqb (zr_rc zr) Z_OK) (Z.eqb (zr_rc zr) Z_STREAM_END) then DSL_OK else DSL_LIBERR))) (PA_model.vnote_d true (app (s "  tin=") (app (udecZ (zs_total_in (zr_strm zr))) (app (s " tout=") (app (udecZ (zs_total_out (zr_strm zr))) (app (s " adler=") (app (hex8 (zs_adler (zr_strm zr))) (app (s " dtype=") (app (sdecZ (zs_data_type (zr_strm zr))) nl)))))))) (PA_model.vnote_d true (firstn 239 (report_line (s "def_push") (zr_rc zr) (zr_output zr))) (PA_model.vnote_d true (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl)))))))))))) Dt)))) st12 (arm_postS librep hp F 10 d m sv (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) (MS (mkR (Z_to_bv 64 S_DP_RET_NOTE2) (wz SPD) (wz (ac_gp F)) (wz RATP) w0c w1c w2c (Z_to_bv 64 (Z.add (ac_sp F) S_V_OFF)) (Z_to_bv 64 (zlength inb)) w3c w4c w5c w6c w7c w8c w9c w10c (Z_to_bv 64 pv) (Z_to_bv 64 (zr_rc zr)) (Z_to_bv 64 (Z.modulo u16v 16385)) (Z_to_bv 64 (Z.modulo fl8 7)) (Z_to_bv 64 (zlength (zr_output zr))) (Z_to_bv 64 S_DP_STATICS) s8 s9 s10 s11 w11c w12c w13c w14c) FR12 (Z_to_bv 64 S_DP_RET_NOTE2) fc12 None m12 (seg_rom psegsS)).
  Proof using HPUT KEEP KEEPFILE KILL LR_DEF_MSG LR_FRAME LR_VM MSG TW.
    intros F d st a1 a2 a3 a4 a5 a6 s8 s9 s10 s11 sv m AOK c LSV SPD LA LBL V HP A16 ALO ALS AAB AB47 RM3 lo1 hi1 slot hnv d2 st2 m2 pv MF2 SLT A2 Z1 Z2 Z3 Z4 Z5 PRA inb d3 m4 c4 K34 MF34 PR34 LA4 LBL4 HP4 PVP4 PVT4 m5 MU5 WM5 u16p u16v d4 KbO m6 MU6 WM6 pc6 d5 fl8 K5O CAPR sp1 SA St INs PVA PVE m7 MU7 WM7 loc7 ds' zr MF4' MF5' m8 RCR OUTR OUTB e'' Dt PR78 WF8 c9 m9 MU9 WM9 DIt PWS9' m10 PR10 SO10 WF10 NTHT' DtO DtP MFh OUT10 m11 PR11 MU11 WM11 VDH VOBg PV11 WF11 FL st12 w0c w1c w2c w3c w4c w5c w6c w7c w8c w9c w10c w11c w12c w13c w14c FR12 fc12 m12 FC12 MC12 FRc12 PR12 MU12 WM12 LOC0 RM2.
    try clear AL AH.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
     
    pose proof MC12 as (LA12 & LBL12 & V12 & REL12 & WF12 & CH12 & SCR12 & HP12 & C6B12 & LR12 & AEF12 & SO12b & PAY12 & CFG12
                        & IB112 & IB212 & IB312 & ERR12 & UP12 & UR12 & SYS12 & SB12 & MEMI12 & ST12 & AUX12 & GZ12).
    destruct (LR_DEF_MSG _ _ _ _ _ slot (zr_strm zr) ds' (Z.lor hnv DEF_USED) LR12 SLT ltac:(rewrite !VDH, NTHT'; reflexivity))
      as (ma & MA12 & MSGC12 & PV8).
    rewrite (PV11 _ PWS9') in MSGC12, PV8.
    try unfold wz.
    apply PA_fr_lib.implM_prefix'.
    eapply (dw_s8 _ SPD (ac_sp F + S_V_OFF) pv m12 FR12 fc12).
    apply evt_done.
    eapply implMD_bind.
    { eapply (MSG librep hp LR_FRAME LR_VM TW F SPD _ st12 m12 _ (zr_strm zr) pv ma (CB 232 loc7 :: map C8 sv));
        [ exact AOK | exact MC12 | exact FRc12
        | cbn [cells_size csize]; rewrite cs_mapC8_10, LSV; clear - A16; unfold SPD, S_DS_FRAME in *; lia
        | clear - A16; unfold SPD, S_DS_FRAME in *; lia
        | unfold SPD; lia
        | clear - ALS; unfold S_VNOTE_DEPTH, ARM_STACK_S in *; lia
        | exact MA12
        | unfold wz; exact MSGC12
        | exact PV8
        | clear - PVP4; lia
        | clear - PVP4 PVT4 AH AL ALO ALS; unfold S_V_OFF, SPD, S_DS_FRAME, ARM_STACK_S in *; lia
        | rewrite !VOBg;
          fold (push_lineS10 (WB_OF hnv) (fl8 mod 7) (zlength inb) (u16v mod 16385) (zr_rc zr) (zlength inb - zr_consumed zr));
          fold (cnt_lineS10 (zs_total_in (zr_strm zr)) (zs_total_out (zr_strm zr)) (zs_adler (zr_strm zr)) (zs_data_type (zr_strm zr)));
          lazymatch goal with |- context [?zl (push_lineS10 ?a1 ?a2 ?a3 ?a4 ?a5 ?a6)] =>
            pose proof (push_lineS10_len a1 a2 a3 a4 a5 a6 : 1 <= zl (push_lineS10 a1 a2 a3 a4 a5 a6) <= 239) as PLL end;
          lazymatch goal with |- context [?zl (cnt_lineS10 ?b1 ?b2 ?b3 ?b4)] =>
            pose proof (cnt_lineS10_len b1 b2 b3 b4 : 1 <= zl (cnt_lineS10 b1 b2 b3 b4) <= 239) as CLL end;
          lazymatch goal with |- context [?zl (firstn 239 ?x)] => pose proof (FL x : zl (firstn 239 x) <= 239) as FL1 end;
          rewrite DtO;
          pose proof K34 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & K3O & _);
          pose proof (mf_out_bytes _ _ _ MF2) as OBM;
          rewrite K5O, KbO, K3O;
          clear - OBM RM3 PLL FL1 CLL; try unfold ARM_OUT_MAX in *; try unfold ARM_NOTES_MAX in *;
          try unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseM.GZCLOSE_TICKS_S in *; lia
        | exact FC12 ]. }
     
    exact (defpush10_msgpost_tail F d st s8 s9 s10 s11 sv m AOK c LSV LA LBL V HP A16 ALO ALS AAB AB47 RM3 lo1 hi1 slot hnv d2 st2 m2 pv MF2 SLT A2 Z1 Z2 Z3 Z4 Z5 PRA inb d3 m4 c4 K34 MF34 PR34 LA4 LBL4 HP4 PVP4 PVT4 m5 MU5 WM5 u16p u16v d4 KbO m6 MU6 WM6 pc6 d5 fl8 K5O CAPR sp1 SA St INs PVA PVE m7 MU7 WM7 loc7 ds' zr MF4' MF5' m8 RCR OUTR OUTB e'' Dt PR78 WF8 c9 m9 MU9 WM9 DIt PWS9' m10 PR10 SO10 WF10 NTHT' DtO DtP MFh OUT10 m11 PR11 MU11 WM11 VDH PV11 WF11 FL m12 PR12 MU12 WM12 WF12 LOC0 RM2).
     
  Qed.

   
  Lemma defpush10_counters_tail :
    forall (F : actxS),
    forall (d : dstate bptr zt zobj),
    forall (st : PState),
    forall (a1 a2 a3 a4 a5 a6 s8 s9 s10 s11 : bv 64),
    forall (sv : list (bv 64)),
    forall (m : forall _ : bv 64, option (bv 8)),
    forall (AOK : sactx_ok F),
    forall (c : vmc),
    forall (LSV : eq (Datatypes.length sv) 13%nat),
    let SPD : Z := Z.sub (ac_sp F) S_DS_FRAME in
    forall (LA LBL : list block),
    forall (V : VAT psegsS m (Z.add (ac_sp F) S_V_OFF) c),
    forall (HP : RHEAP st (app (ac_lb F) (app LA LBL)) m),
    forall (A16 : eq (Z.modulo (ac_sp F) 16) 0),
    forall (ALO : Z.le ATOP (ac_lo F)),
    forall (ALS : Z.le (Z.add (ac_lo F) ARM_STACK_S) SPD),
    forall (AAB : Z.le (Z.add (ac_sp F) S_TR_FRAME) (ac_ab F)),
    forall (AB47 : Z.le (ac_ab F) (Z.pow 2 47)),
    forall (RM3 : Z.lt (Z.add (d_out_bytes d) ARM_OUT_MAX) (Z.pow 2 62)),
    forall (lo1 hi1 : list (bv 8)),
    forall (slot : N),
    forall (hnv : Z),
    forall (d2 : dstate bptr zt zobj),
    forall (st2 : PState),
    forall (m2 : forall _ : bv 64, option (bv 8)),
    forall (pv : Z),
    forall (MF2 : mf (Z.add 6 GzCloseM.GZCLOSE_TICKS_S) d d2),
    forall (SLT : N.lt slot 16),
    forall (A2 : Z),
    forall (Z1 : Z.lt 0 A2),
    forall (Z2 : eq (Z.modulo A2 16) 0),
    forall (Z3 : Z.le 0 16400),
    forall (Z4 : Z.le (Z.add A2 16400) ATOP),
    forall (Z5 : or (Z.le (Z.add A2 16400) AddrPS.img_lo) (Z.le AddrPS.img_hi A2)),
    forall (PRA : presS F (winArmS F) m m2),
    forall (inb : list Z),
    forall (d3 : dstate bptr zt zobj),
    forall (m4 : forall _ : bv 64, option (bv 8)),
    forall (c4 : vmc),
    forall (K34 : PA_model.dkeep d2 d3),
    forall (MF34 : mf 0 d2 d3),
    forall (PR34 : presS F (winVS F) m2 m4),
    forall (LA4 LBL4 : list block),
    forall (HP4 : RHEAP st2 (app (ac_lb F) (app LA4 LBL4)) m4),
    forall (PVP4 : Z.lt 0 pv),
    forall (PVT4 : Z.le (Z.add pv 112) ATOP),
    forall (m5 : forall _ : bv 64, option (bv 8)),
    forall (MU5 : munch (cons (pair (Z.add (Z.add (ac_sp F) S_V_OFF) 16) (Z.add (Z.add (ac_sp F) S_V_OFF) 24)) nil) m4 m5),
    forall (WM5 : wmono psegsS m4 m5),
    forall (u16p u16v : Z),
    forall (d4 : dstate bptr zt zobj),
    forall (KbO : eq (d_out_bytes d4) (d_out_bytes d3)),
    forall (m6 : forall _ : bv 64, option (bv 8)),
    forall (MU6 : munch (cons (pair (Z.add (Z.add (ac_sp F) S_V_OFF) 16) (Z.add (Z.add (ac_sp F) S_V_OFF) 24)) nil) m5 m6),
    forall (WM6 : wmono psegsS m5 m6),
    forall (pc6 : Z),
    forall (d5 : dstate bptr zt zobj),
    forall (fl8 : Z),
    forall (K5O : eq (d_out_bytes d5) (d_out_bytes d4)),
    forall (CAPR : and (Z.le 0 (Z.modulo u16v 16385)) (Z.lt (Z.modulo u16v 16385) 16385)),
    forall (sp1 : bptr),
    forall (SA St : Z),
    forall (INs : In (pair (pair sp1 SA) St) (lib_arena LA4)),
    forall (PVA : eq pv (Z.add SA 16)),
    forall (PVE : Z.le (Z.add pv 112) (Z.add SA St)),
    forall (m7 : forall _ : bv 64, option (bv 8)),
    forall (MU7 : munch (cons (pair pv (Z.add pv 12)) (cons (pair (Z.add pv 24) (Z.add pv 36)) nil)) m6 m7),
    forall (WM7 : wmono psegsS m6 m7),
    forall (PWS6 : eq (nthN slot (pws (set_pc c4 pc6)) 0) pv),
    forall (loc7 : list (bv 8)),
    forall (ds' : deflate_state),
    forall (zr : ZRet),
    forall (MF4' : mf 0 d3 d4),
    forall (MF5' : mf 0 d4 d5),
    forall (m8 : forall _ : bv 64, option (bv 8)),
    forall (RCR : and (Z.le (Z.opp (Z.pow 2 31)) (zr_rc zr)) (Z.lt (zr_rc zr) (Z.pow 2 31))),
    forall (OUTR : and (Z.le 0 (zlength (zr_output zr))) (Z.le (zlength (zr_output zr)) (Z.modulo u16v 16385))),
    forall (OUTB : Forall (fun b : Z => and (Z.le 0 b) (Z.lt b 256)) (zr_output zr)),
    forall (e'' : handle zobj),
    forall (Dt : dstate bptr zt zobj),
    forall (PR78 : presS F (fun _ : Z => False) m7 m8),
    forall (WF8 : vm_wf d5),
    forall (c9 : vmc),
    forall (m9 : forall _ : bv 64, option (bv 8)),
    forall (MU9 : munch (cons (pair (Z.add (Z.add (ac_sp F) S_V_OFF) 192) (Z.add (Z.add (ac_sp F) S_V_OFF) 576)) nil) m8 m9),
    forall (WM9 : wmono psegsS m8 m9),
    forall (DIt : dinv Dt),
    forall (PWS9' : eq (pws c9) (pws (set_pc c4 pc6))),
    forall (m10 : forall _ : bv 64, option (bv 8)),
    forall (PR10 : presS F (winVS F) m9 m10),
    forall (SO10 : rw_cells psegsS m10 (Z.add PDSL_STATICS 16) (cons (C8 (Z_to_bv 64 (Z.add A2 16))) nil)),
    forall (WF10 : vm_wf (PA_model.vnote_d true (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl)))))))))))) Dt)),
    forall (NTHT' : eq (nthN slot (d_h Dt) h_empty) {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := Z.lor hnv DEF_USED |}),
    forall (DtO : eq (d_out_bytes Dt) (d_out_bytes d5)),
    forall (DtP : and (eq (d_pc Dt) (d_pc d5)) (eq (d_fe Dt) (d_fe d5))),
    forall (MFh : mf 0 d5 Dt),
    forall (OUT10 : bytes_at psegsS m10 (Z.add A2 16) (to_bytes (zr_output zr))),
    forall (st11 : PState),
    forall (w0b w1b w2b w3b w4b w5b w6b w7b w8b w9b w10b w11b w12b w13b w14b : bv 64),
    forall (FR11 : bvmap 5 (bv 64)),
    forall (fc11 : bv 32),
    forall (m11 : forall _ : bv 64, option (bv 8)),
    forall (FC11 : frm0 fc11),
    forall (MC11 : MemInvSc librep hp F (PA_model.vnote_d true (firstn 239 (report_line (s "def_push") (zr_rc zr) (zr_output zr))) (PA_model.vnote_d true (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl)))))))))))) Dt)) st11 m11 (P_vnote.vnote_vmc_f true (firstn 239 (report_line (s "def_push") (zr_rc zr) (zr_output zr))) (P_vnote.vnote_vmc_f true (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl)))))))))))) c9 (zlength (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl))))))))))))) (P_vnote.vnote_emitted c9 (zlength (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl))))))))))))))) (zlength (firstn 239 (report_line (s "def_push") (zr_rc zr) (zr_output zr)))) (P_vnote.vnote_emitted (P_vnote.vnote_vmc_f true (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl)))))))))))) c9 (zlength (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl))))))))))))) (P_vnote.vnote_emitted c9 (zlength (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl))))))))))))))) (zlength (firstn 239 (report_line (s "def_push") (zr_rc zr) (zr_output zr))))))),
    forall (FRc11 : rw_cells psegsS m11 SPD (cons (CB 232 loc7) (map C8 sv))),
    forall (PR11 : presS F (winVS F) m10 m11),
    forall (MU11 : munch (noteW_GS F SPD) m10 m11),
    forall (WM11 : wmono psegsS m10 m11),
    forall (LOC0 : GzLocaleP.LOCALE_OK psegsS m (Z_to_bv 64 RATP)),
    forall (RM2 : d_alloc_n d + ARM_TICKS_MAX < 2^31),
    implM psegsS (bindD (ZArmsGen.note_counters ps_so set_so_ps (zr_strm zr)) (fun _ : unit => bindD (ZArmsGen.note_msg ps_so set_so_ps (zr_strm zr)) (fun _ : unit => bindD (ZArmsD.keepD raw_malloc raw_free K_ZBUF (zr_output zr)) (fun _ : unit => ret (if orb (Z.eqb (zr_rc zr) Z_OK) (Z.eqb (zr_rc zr) Z_STREAM_END) then DSL_OK else DSL_LIBERR)))) (PA_model.vnote_d true (firstn 239 (report_line (s "def_push") (zr_rc zr) (zr_output zr))) (PA_model.vnote_d true (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl)))))))))))) Dt))) st11 (arm_postS librep hp F 10 d m sv (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) (MS (mkR (Z_to_bv 64 S_DP_RET_REPORT) (wz SPD) (wz (ac_gp F)) (wz RATP) w0b w1b w2b (Z_to_bv 64 (Z.add (ac_sp F) S_V_OFF)) (Z_to_bv 64 (zlength inb)) w3b w4b w5b w6b w7b w8b w9b w10b (Z_to_bv 64 pv) (Z_to_bv 64 (zr_rc zr)) (Z_to_bv 64 (Z.modulo u16v 16385)) (Z_to_bv 64 (Z.modulo fl8 7)) (Z_to_bv 64 (zlength (zr_output zr))) (Z_to_bv 64 S_DP_STATICS) s8 s9 s10 s11 w11b w12b w13b w14b) FR11 (Z_to_bv 64 S_DP_RET_REPORT) fc11 None m11 (seg_rom psegsS)).
  Proof using HPUT KEEP KEEPFILE KILL LRC_CNT LR_DEF_MSG LR_FRAME LR_VM MSG NOTE TW.
    intros F d st a1 a2 a3 a4 a5 a6 s8 s9 s10 s11 sv m AOK c LSV SPD LA LBL V HP A16 ALO ALS AAB AB47 RM3 lo1 hi1 slot hnv d2 st2 m2 pv MF2 SLT A2 Z1 Z2 Z3 Z4 Z5 PRA inb d3 m4 c4 K34 MF34 PR34 LA4 LBL4 HP4 PVP4 PVT4 m5 MU5 WM5 u16p u16v d4 KbO m6 MU6 WM6 pc6 d5 fl8 K5O CAPR sp1 SA St INs PVA PVE m7 MU7 WM7 PWS6 loc7 ds' zr MF4' MF5' m8 RCR OUTR OUTB e'' Dt PR78 WF8 c9 m9 MU9 WM9 DIt PWS9' m10 PR10 SO10 WF10 NTHT' DtO DtP MFh OUT10 st11 w0b w1b w2b w3b w4b w5b w6b w7b w8b w9b w10b w11b w12b w13b w14b FR11 fc11 m11 FC11 MC11 FRc11 PR11 MU11 WM11 LOC0 RM2.
    try clear AL AH.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
     
    assert (VDH : forall l D, d_h (PA_model.vnote_d true l D) = d_h D)
      by (intros l D; unfold PA_model.vnote_d; repeat match goal with |- context [if ?b then _ else _] => destruct b end; reflexivity).
    assert (VOBg : forall l D, d_out_bytes (PA_model.vnote_d true l D) = d_out_bytes D + zlength l)
      by (intros l D; unfold PA_model.vnote_d; repeat match goal with |- context [if ?b then _ else _] => destruct b end; reflexivity).
    pose proof (LRC_CNT F _ st11 m11 _ slot (zr_strm zr) ds' AOK MC11 SLT ltac:(rewrite !VDH, NTHT'; reflexivity)) as CNT11.
    destruct CNT11 as (TI11 & TO11 & DT11 & AD11 & TIR11 & TOR11 & ADR11 & DTR11).
    change AddrPS.o_z_stream__total_in with 16 in TI11. change AddrPS.o_z_stream__total_out with 40 in TO11.
    change AddrPS.o_z_stream__data_type with 88 in DT11. change AddrPS.o_z_stream__adler with 96 in AD11.
    assert (PV11 : forall cc, pws cc = pws (set_pc c4 pc6) -> nthN slot (pws cc) 0 = pv) by (intros cc E; rewrite E; exact PWS6).
    rewrite (PV11 _ PWS9') in TI11, TO11, DT11, AD11.
    pose proof MC11 as (LA11 & LBL11 & V11 & REL11 & WF11 & CH11 & SCR11 & HP11 & C6B11 & LR11 & AEF11 & SO11b & PAY11 & CFG11
                        & IB111 & IB211 & IB311 & ERR11 & UP11 & UR11 & SYS11 & SB11 & MEMI11 & ST11 & AUX11 & GZ11).
     
    unfold ZArmsGen.note_counters.
    apply PA_fr_lib.implM_prefix'.
    try unfold wz.
    eapply (dw_s7 _ SPD (ac_sp F + S_V_OFF) pv (zs_total_in (zr_strm zr)) (zs_total_out (zr_strm zr)) (zs_data_type (zr_strm zr))
              (zs_adler (zr_strm zr)) m11 FR11 fc11);
      [exact TIR11| exact TOR11| exact ADR11| exact DTR11| exact MEMI11| exact TI11| exact TO11| exact DT11| exact AD11|].
    apply evt_done.
    assert (FL : forall x : list Z, zlength (firstn 239 x) <= 239)
      by (intros x; unfold zlength; rewrite firstn_length; generalize (Nat.le_min_l 239 (length x));
          generalize (Nat.min 239 (length x)); intros n Hn; lia).
    eapply implMD_bind.
    { eapply (NOTE librep hp LR_FRAME LR_VM TW F SPD _ st11 m11 _ ZF_tin _ _ S_FMT_DP_CNT [] (CB 232 loc7 :: map C8 sv));
        [ exact AOK | exact MC11 | exact FRc11
        | cbn [cells_size csize]; rewrite cs_mapC8_10, LSV; clear - A16; unfold SPD, S_DS_FRAME in *; lia
        | clear - A16; unfold SPD, S_DS_FRAME in *; lia
        | unfold SPD; lia
        | clear - ALS; unfold S_VNOTE_DEPTH, ARM_STACK_S in *; lia
        | cbn [u64s map app]; apply bytes_at_nil; clear - AL ALO ALS A16 AAB AB47; unfold SPD, S_DS_FRAME, ARM_STACK_S, S_TR_FRAME in *; lia
        | vm_compute; reflexivity
        | idtac
        | apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Sp.A_notecntL.zline_tin; [exact TIR11| exact TOR11| exact ADR11| exact DTR11]
        | vm_compute; reflexivity
        | apply (cnt_lineS10_len (zs_total_in (zr_strm zr)) (zs_total_out (zr_strm zr)) (zs_adler (zr_strm zr)) (zs_data_type (zr_strm zr)))
        | apply (cnt_lineS10_bytes (zs_total_in (zr_strm zr)) (zs_total_out (zr_strm zr)) (zs_adler (zr_strm zr)) (zs_data_type (zr_strm zr)))
        | unfold zlength; cbn [length Z.of_nat]; clear - AL ALO ALS A16; unfold SPD, S_V_OFF, S_DS_FRAME, ARM_STACK_S in *; lia
        | rewrite !VOBg;
          fold (push_lineS10 (WB_OF hnv) (fl8 mod 7) (zlength inb) (u16v mod 16385) (zr_rc zr) (zlength inb - zr_consumed zr));
          lazymatch goal with |- context [?zl (push_lineS10 ?a1 ?a2 ?a3 ?a4 ?a5 ?a6)] =>
            pose proof (push_lineS10_len a1 a2 a3 a4 a5 a6 : 1 <= zl (push_lineS10 a1 a2 a3 a4 a5 a6) <= 239) as PLL end;
          lazymatch goal with |- context [?zl (firstn 239 ?x)] => pose proof (FL x : zl (firstn 239 x) <= 239) as FL1 end;
          rewrite DtO;
          pose proof K34 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & K3O & _);
          pose proof (mf_out_bytes _ _ _ MF2) as OBM;
          rewrite K5O, KbO, K3O;
          clear - OBM RM3 PLL FL1; try unfold ARM_OUT_MAX in *; try unfold ARM_NOTES_MAX in *;
          try unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseM.GZCLOSE_TICKS_S in *; lia
        | exact FC11 ].
      cbn [Pf_iface.args_static Pf_iface.arg_static app];
        repeat split; try (clear - TIR11 TOR11 ADR11 DTR11; lia);
        first [ apply unsigned_lit; clear - TIR11 TOR11 ADR11 DTR11; lia
              | rewrite Z_to_bv_unsigned; try unfold bv_wrap; change (bv_modulus 64) with (2^64); apply mod64_mod32S10 ]. }
    cbv beta. intros [] d12 st12 ms12 PO12.
    destruct PO12 as (w0c & w1c & w2c & w3c & w4c & w5c & w6c & w7c & w8c & w9c & w10c & w11c & w12c & w13c & w14c
                      & FR12 & fc12 & m12 & -> & FC12 & Ed12
                      & MC12 & FRc12 & PR12 & MU12 & WM12).
    cbn [snd] in Ed12. subst d12. cbn [snd] in MC12.
    rewrite (ret_pc_even S_DP_RET_NOTE2) by (unfold S_DP_RET_NOTE2; cbn; lia).
     
    exact (defpush10_msg_tail F d st a1 a2 a3 a4 a5 a6 s8 s9 s10 s11 sv m AOK c LSV LA LBL V HP A16 ALO ALS AAB AB47 RM3 lo1 hi1 slot hnv d2 st2 m2 pv MF2 SLT A2 Z1 Z2 Z3 Z4 Z5 PRA inb d3 m4 c4 K34 MF34 PR34 LA4 LBL4 HP4 PVP4 PVT4 m5 MU5 WM5 u16p u16v d4 KbO m6 MU6 WM6 pc6 d5 fl8 K5O CAPR sp1 SA St INs PVA PVE m7 MU7 WM7 loc7 ds' zr MF4' MF5' m8 RCR OUTR OUTB e'' Dt PR78 WF8 c9 m9 MU9 WM9 DIt PWS9' m10 PR10 SO10 WF10 NTHT' DtO DtP MFh OUT10 m11 PR11 MU11 WM11 VDH VOBg PV11 WF11 FL st12 w0c w1c w2c w3c w4c w5c w6c w7c w8c w9c w10c w11c w12c w13c w14c FR12 fc12 m12 FC12 MC12 FRc12 PR12 MU12 WM12 LOC0 RM2).
     
  Qed.

   
   
  Lemma defpush10_notes_tail :
    forall (F : actxS),
    forall (d : dstate bptr zt zobj),
    forall (st : PState),
    forall (a1 a2 a3 a4 a5 a6 s8 s9 s10 s11 : bv 64),
    forall (sv : list (bv 64)),
    forall (m : forall _ : bv 64, option (bv 8)),
    forall (AOK : sactx_ok F),
    forall (c : vmc),
    forall (LSV : eq (Datatypes.length sv) 13%nat),
    let SPD : Z := Z.sub (ac_sp F) S_DS_FRAME in
    forall (LA LBL : list block),
    forall (V : VAT psegsS m (Z.add (ac_sp F) S_V_OFF) c),
    forall (HP : RHEAP st (app (ac_lb F) (app LA LBL)) m),
    forall (A16 : eq (Z.modulo (ac_sp F) 16) 0),
    forall (ALO : Z.le ATOP (ac_lo F)),
    forall (ALS : Z.le (Z.add (ac_lo F) ARM_STACK_S) SPD),
    forall (AAB : Z.le (Z.add (ac_sp F) S_TR_FRAME) (ac_ab F)),
    forall (AB47 : Z.le (ac_ab F) (Z.pow 2 47)),
    forall (RM3 : Z.lt (Z.add (d_out_bytes d) ARM_OUT_MAX) (Z.pow 2 62)),
    forall (lo1 : list (bv 8)),
    forall (hi1 : list (bv 8)),
    forall (slot : N),
    forall (hnv : Z),
    forall (d2 : dstate bptr zt zobj),
    forall (st2 : PState),
    forall (m2 : forall _ : bv 64, option (bv 8)),
    forall (pv : Z),
    forall (MF2 : mf (Z.add 6 GzCloseM.GZCLOSE_TICKS_S) d d2),
    forall (SLT : N.lt slot 16),
    forall (A2 : Z),
    forall (Z1 : Z.lt 0 A2),
    forall (Z2 : eq (Z.modulo A2 16) 0),
    forall (Z3 : Z.le 0 16400),
    forall (Z4 : Z.le (Z.add A2 16400) ATOP),
    forall (Z5 : or (Z.le (Z.add A2 16400) AddrPS.img_lo) (Z.le AddrPS.img_hi A2)),
    forall (PRA : presS F (winArmS F) m m2),
    forall (inb : list Z),
    forall (d3 : dstate bptr zt zobj),
    forall (m4 : forall _ : bv 64, option (bv 8)),
    forall (c4 : vmc),
    forall (K34 : PA_model.dkeep d2 d3),
    forall (MF34 : mf 0 d2 d3),
    forall (PR34 : presS F (winVS F) m2 m4),
    forall (LA4 LBL4 : list block),
    forall (HP4 : RHEAP st2 (app (ac_lb F) (app LA4 LBL4)) m4),
    forall (PVP4 : Z.lt 0 pv),
    forall (PVT4 : Z.le (Z.add pv 112) ATOP),
    forall (m5 : forall _ : bv 64, option (bv 8)),
    forall (MU5 : munch (cons (pair (Z.add (Z.add (ac_sp F) S_V_OFF) 16) (Z.add (Z.add (ac_sp F) S_V_OFF) 24)) nil) m4 m5),
    forall (WM5 : wmono psegsS m4 m5),
    forall (u16p : Z),
    forall (u16v : Z),
    forall (KC : forall _ : N, MD PState bptr zt zobj Z),
    forall (d4 : dstate bptr zt zobj),
    forall (KbO : eq (d_out_bytes d4) (d_out_bytes d3)),
    forall (m6 : forall _ : bv 64, option (bv 8)),
    forall (MU6 : munch (cons (pair (Z.add (Z.add (ac_sp F) S_V_OFF) 16) (Z.add (Z.add (ac_sp F) S_V_OFF) 24)) nil) m5 m6),
    forall (WM6 : wmono psegsS m5 m6),
    forall (pc6 : Z),
    forall (d5 : dstate bptr zt zobj),
    forall (fl8 : Z),
    forall (K5O : eq (d_out_bytes d5) (d_out_bytes d4)),
    forall (CAPR : and (Z.le 0 (Z.modulo u16v 16385)) (Z.lt (Z.modulo u16v 16385) 16385)),
    forall (sp1 : bptr),
    forall (SA St : Z),
    forall (INs : In (pair (pair sp1 SA) St) (lib_arena LA4)),
    forall (PVA : eq pv (Z.add SA 16)),
    forall (PVE : Z.le (Z.add pv 112) (Z.add SA St)),
    forall (m7 : forall _ : bv 64, option (bv 8)),
    forall (MU7 : munch (cons (pair pv (Z.add pv 12)) (cons (pair (Z.add pv 24) (Z.add pv 36)) nil)) m6 m7),
    forall (WM7 : wmono psegsS m6 m7),
    forall (PWS6 : eq (nthN slot (pws (set_pc c4 pc6)) 0) pv),
    forall (loc7 : list (bv 8)),
    forall (ds' : deflate_state),
    forall (zr : ZRet),
    forall (MF4' : mf 0 d3 d4),
    forall (MF5' : mf 0 d4 d5),
    forall (m8 : forall _ : bv 64, option (bv 8)),
    forall (RCR : and (Z.le (Z.opp (Z.pow 2 31)) (zr_rc zr)) (Z.lt (zr_rc zr) (Z.pow 2 31))),
    forall (OUTR : and (Z.le 0 (zlength (zr_output zr))) (Z.le (zlength (zr_output zr)) (Z.modulo u16v 16385))),
    forall (OUTB : Forall (fun b : Z => and (Z.le 0 b) (Z.lt b 256)) (zr_output zr)),
    forall (e'' : handle zobj),
    forall (Dt : dstate bptr zt zobj),
    forall (OUT8 : bytes_at psegsS m8 (Z.add A2 16) (to_bytes (zr_output zr))),
    forall (PR78 : presS F (fun _ : Z => False) m7 m8),
    forall (WF8 : vm_wf d5),
    forall (c9 : vmc),
    forall (m9 : forall _ : bv 64, option (bv 8)),
    forall (MU9 : munch (cons (pair (Z.add (Z.add (ac_sp F) S_V_OFF) 192) (Z.add (Z.add (ac_sp F) S_V_OFF) 576)) nil) m8 m9),
    forall (WM9 : wmono psegsS m8 m9),
    forall (DIt : dinv Dt),
    forall (PWS9' : eq (pws c9) (pws (set_pc c4 pc6))),
    forall (st10 : PState),
    forall (w0a w1a w2a w8a w9a w10a w11a w12a w13a w14a : bv 64),
    forall (FR10 : bvmap 5 (bv 64)),
    forall (fc10 : bv 32),
    forall (m10 : forall _ : bv 64, option (bv 8)),
    forall (FC10 : frm0 fc10),
    forall (MC10 : MemInvSc librep hp F (PA_model.vnote_d true (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl)))))))))))) Dt) st10 m10 (P_vnote.vnote_vmc_f true (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl)))))))))))) c9 (zlength (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl))))))))))))) (P_vnote.vnote_emitted c9 (zlength (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl)))))))))))))))),
    forall (FRc10 : rw_cells psegsS m10 SPD (cons (CB 232 loc7) (map C8 sv))),
    forall (PR10 : presS F (winVS F) m9 m10),
    forall (MU10 : munch (noteW_GS F SPD) m9 m10),
    forall (SO10 : rw_cells psegsS m10 (Z.add PDSL_STATICS 16) (cons (C8 (Z_to_bv 64 (Z.add A2 16))) nil)),
    forall (WF10 : vm_wf (PA_model.vnote_d true (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl)))))))))))) Dt)),
    forall (NTHT' : eq (nthN slot (d_h Dt) h_empty) {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := Z.lor hnv DEF_USED |}),
    forall (DtO : eq (d_out_bytes Dt) (d_out_bytes d5)),
    forall (DtP : and (eq (d_pc Dt) (d_pc d5)) (eq (d_fe Dt) (d_fe d5))),
    forall (MFh : mf 0 d5 Dt),
    forall (LOC0 : GzLocaleP.LOCALE_OK psegsS m (Z_to_bv 64 RATP)),
    forall (RM2 : d_alloc_n d + ARM_TICKS_MAX < 2^31),
    evt psegsS (fun ms' : machine_state => implM psegsS (bindD (zreport ps_so set_so_ps (s "def_push") (zr_rc zr) (zr_output zr)) (fun _ : unit => bindD (ZArmsGen.note_counters ps_so set_so_ps (zr_strm zr)) (fun _ : unit => bindD (ZArmsGen.note_msg ps_so set_so_ps (zr_strm zr)) (fun _ : unit => bindD (ZArmsD.keepD raw_malloc raw_free K_ZBUF (zr_output zr)) (fun _ : unit => ret (if orb (Z.eqb (zr_rc zr) Z_OK) (Z.eqb (zr_rc zr) Z_STREAM_END) then DSL_OK else DSL_LIBERR))))) (PA_model.vnote_d true (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl)))))))))))) Dt)) st10 (arm_postS librep hp F 10 d m sv (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) ms') (MS (mkR (Z_to_bv 64 S_DP_RET_REPORT) (Z_to_bv 64 SPD) (wz (ac_gp F)) (wz RATP) w0a w1a w2a (Z_to_bv 64 (Z.add (ac_sp F) S_V_OFF)) (Z_to_bv 64 (zlength inb)) (Z_to_bv 64 (Z.add (ac_sp F) S_V_OFF)) (Z_to_bv 64 S_DP_NAME) (Z_to_bv 64 (zr_rc zr)) (Z_to_bv 64 (Z.add A2 16)) (Z_to_bv 64 (zlength (zr_output zr))) w8a w9a w10a (Z_to_bv 64 pv) (Z_to_bv 64 (zr_rc zr)) (Z_to_bv 64 (Z.modulo u16v 16385)) (Z_to_bv 64 (Z.modulo fl8 7)) (Z_to_bv 64 (zlength (zr_output zr))) (Z_to_bv 64 S_DP_STATICS) s8 s9 s10 s11 w11a w12a w13a w14a) FR10 (Z_to_bv 64 AddrPS.f_dsl_report) fc10 None m10 (seg_rom psegsS)).
  Proof using HPUT KEEP KEEPFILE KILL LRC_CNT LR_DEF_MSG LR_FRAME LR_VM MSG NOTE REP TW.
    intros F d st a1 a2 a3 a4 a5 a6 s8 s9 s10 s11 sv m AOK c LSV SPD LA LBL V HP A16 ALO ALS AAB AB47 RM3 lo1 hi1 slot hnv d2 st2 m2 pv MF2 SLT A2 Z1 Z2 Z3 Z4 Z5 PRA inb d3 m4 c4 K34 MF34 PR34 LA4 LBL4 HP4 PVP4 PVT4 m5 MU5 WM5 u16p u16v KC d4 KbO m6 MU6 WM6 pc6 d5 fl8 K5O CAPR sp1 SA St INs PVA PVE m7 MU7 WM7 PWS6 loc7 ds' zr MF4' MF5' m8 RCR OUTR OUTB e'' Dt OUT8 PR78 WF8 c9 m9 MU9 WM9 DIt PWS9' st10 w0a w1a w2a w8a w9a w10a w11a w12a w13a w14a FR10 fc10 m10 FC10 MC10 FRc10 PR10 MU10 SO10 WF10 NTHT' DtO DtP MFh LOC0 RM2.
    try clearbody c9. try clearbody Dt. try clearbody e''. try clearbody pc6. try clearbody fl8. try clearbody loc7.
    try clearbody lo1. try clearbody hi1. try clearbody u16v. try clearbody u16p. try clearbody d4. try clearbody KC.
    try clear AL AH.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
     
    assert (OUT10 : bytes_at psegsS m10 (A2 + 16) (to_bytes (zr_output zr))).
    { eapply bytes_at_transport; [eapply bytes_at_transport; [exact OUT8| exact MU9|]| exact MU10|];
        rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.ModelInv.length_to_bytes; cbn;
        clear - Z1 Z2 Z3 Z4 Z5 AH AL ALO ALS A16 OUTR CAPR; unfold zlength in OUTR; unfold S_V_OFF, SPD, S_DS_FRAME, ARM_STACK_S in *; lia. }
     
    apply evt_done.
    eapply implMD_bind.
    { eapply (REP librep hp LR_FRAME LR_VM TW F SPD _ st10 m10 _ (s"def_push") (zr_output zr) S_DP_NAME (A2 + 16) (zr_rc zr)
                (CB 232 loc7 :: map C8 sv));
        [ exact AOK | exact MC10 | exact FRc10
        | cbn [cells_size csize]; rewrite cs_mapC8_10, LSV; clear - A16; unfold SPD, S_DS_FRAME in *; lia
        | clear - A16; unfold SPD, S_DS_FRAME in *; lia
        | unfold SPD; lia
        | clear - ALS; unfold S_VNOTE_DEPTH, ARM_STACK_S in *; lia
        | vm_compute; reflexivity
        | cbn; lia
        | exact RCR
        | exact OUTB
        | unfold u8ro; exact OUT10
        | clear - Z1 Z4 AH; lia
        | clear - Z1 Z2 Z3 Z4 Z5 AH OUTR CAPR; lia
        | assert (VOB : forall l, d_out_bytes (PA_model.vnote_d true l Dt) = d_out_bytes Dt + zlength l)
            by (intros l; unfold PA_model.vnote_d; repeat match goal with |- context [if ?b then _ else _] => destruct b end; reflexivity);
          rewrite VOB;
          fold (push_lineS10 (WB_OF hnv) (fl8 mod 7) (zlength inb) (u16v mod 16385) (zr_rc zr) (zlength inb - zr_consumed zr));
          pose proof (push_lineS10_len (WB_OF hnv) (fl8 mod 7) (zlength inb) (u16v mod 16385) (zr_rc zr) (zlength inb - zr_consumed zr)) as PLL;
          rewrite DtO;
          pose proof K34 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & K3O & _);
          pose proof (mf_out_bytes _ _ _ MF2) as OBM;
          rewrite K5O, KbO, K3O;
          clear - OBM RM3 PLL; try unfold ARM_OUT_MAX in *; try unfold ARM_NOTES_MAX in *;
          try unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseM.GZCLOSE_TICKS_S in *; lia
        | exact FC10 ]. }
    cbv beta. intros [] d11 st11 ms11 PO11.
    destruct PO11 as (w0b & w1b & w2b & w3b & w4b & w5b & w6b & w7b & w8b & w9b & w10b & w11b & w12b & w13b & w14b
                      & FR11 & fc11 & m11 & -> & FC11 & Ed11
                      & MC11 & FRc11 & PR11 & MU11 & WM11).
    cbn [snd] in Ed11. subst d11. cbn [snd] in MC11.
    rewrite (ret_pc_even S_DP_RET_REPORT) by (unfold S_DP_RET_REPORT; cbn; lia).
     
    exact (defpush10_counters_tail F d st a1 a2 a3 a4 a5 a6 s8 s9 s10 s11 sv m AOK c LSV LA LBL V HP A16 ALO ALS AAB AB47 RM3 lo1 hi1 slot hnv d2 st2 m2 pv MF2 SLT A2 Z1 Z2 Z3 Z4 Z5 PRA inb d3 m4 c4 K34 MF34 PR34 LA4 LBL4 HP4 PVP4 PVT4 m5 MU5 WM5 u16p u16v d4 KbO m6 MU6 WM6 pc6 d5 fl8 K5O CAPR sp1 SA St INs PVA PVE m7 MU7 WM7 PWS6 loc7 ds' zr MF4' MF5' m8 RCR OUTR OUTB e'' Dt PR78 WF8 c9 m9 MU9 WM9 DIt PWS9' m10 PR10 SO10 WF10 NTHT' DtO DtP MFh OUT10 st11 w0b w1b w2b w3b w4b w5b w6b w7b w8b w9b w10b w11b w12b w13b w14b FR11 fc11 m11 FC11 MC11 FRc11 PR11 MU11 WM11 LOC0 RM2).
     
  Qed.

   
  Lemma defpush10_deflate_tail :
    forall (F : actxS),
    forall (d : dstate bptr zt zobj),
    forall (st : PState),
    forall (a1 a2 a3 a4 a5 a6 s3 s6 s8 s9 s10 s11 : bv 64),
    forall (sv : list (bv 64)),
    forall (m : forall _ : bv 64, option (bv 8)),
    forall (AOK : sactx_ok F),
    forall (c : vmc),
    forall (LSV : eq (Datatypes.length sv) 13%nat),
    let SPD : Z := Z.sub (ac_sp F) S_DS_FRAME in
    forall (LA LBL : list block),
    forall (V : VAT psegsS m (Z.add (ac_sp F) S_V_OFF) c),
    forall (HP : RHEAP st (app (ac_lb F) (app LA LBL)) m),
    forall (A16 : eq (Z.modulo (ac_sp F) 16) 0),
    forall (ALO : Z.le ATOP (ac_lo F)),
    forall (ALS : Z.le (Z.add (ac_lo F) ARM_STACK_S) SPD),
    forall (AAB : Z.le (Z.add (ac_sp F) S_TR_FRAME) (ac_ab F)),
    forall (AB47 : Z.le (ac_ab F) (Z.pow 2 47)),
    forall (RM3 : Z.lt (Z.add (d_out_bytes d) ARM_OUT_MAX) (Z.pow 2 62)),
    forall (ESPD : eq (Z.add SPD S_DS_FRAME) (ac_sp F)),
    forall (lo1 jh hi1 : list (bv 8)),
    forall (W3 : list (prod Z Z)),
    forall (slot : N),
    forall (hnv : Z),
    forall (z : zstrm),
    forall (ds : deflate_state),
    forall (d2 : dstate bptr zt zobj),
    forall (st2 : PState),
    forall (FR2 : bvmap 5 (bv 64)),
    forall (fc2 : bv 32),
    forall (m2 : forall _ : bv 64, option (bv 8)),
    forall (pv : Z),
    forall (FC2 : frm0 fc2),
    forall (MF2 : mf (Z.add 6 GzCloseM.GZCLOSE_TICKS_S) d d2),
    forall (SLT : N.lt slot 16),
    forall (HNR : and (Z.le 0 hnv) (Z.lt hnv (Z.pow 2 64))),
    forall (A1 A2 : Z),
    forall (Y1 : Z.lt 0 A1),
    forall (Y4 : Z.le (Z.add A1 8208) ATOP),
    forall (Z1 : Z.lt 0 A2),
    forall (Z2 : eq (Z.modulo A2 16) 0),
    forall (Z3 : Z.le 0 16400),
    forall (Z4 : Z.le (Z.add A2 16400) ATOP),
    forall (Z5 : or (Z.le (Z.add A2 16400) AddrPS.img_lo) (Z.le AddrPS.img_hi A2)),
    forall (PRA : presS F (winArmS F) m m2),
    forall (inb : list Z),
    forall (d3 : dstate bptr zt zobj),
    forall (y5 y6 y7 z15 z16 z17 z28 z29 z30 z31 : bv 64),
    forall (m4 : forall _ : bv 64, option (bv 8)),
    forall (c4 : vmc),
    forall (K34 : PA_model.dkeep d2 d3),
    forall (MF34 : mf 0 d2 d3),
    forall (ILEN : Z.le (zlength inb) 8192),
    forall (IBY : Forall (fun b : Z => and (Z.le 0 b) (Z.lt b 256)) inb),
    forall (PR34 : presS F (winVS F) m2 m4),
    forall (LA4 LBL4 : list block),
    forall (HP4 : RHEAP st2 (app (ac_lb F) (app LA4 LBL4)) m4),
    forall (PVP4 : Z.lt 0 pv),
    forall (PVT4 : Z.le (Z.add pv 112) ATOP),
    forall (no : bv 64),
    forall (w14 : bv 64),
    forall (m5 : forall _ : bv 64, option (bv 8)),
    forall (MU5 : munch (cons (pair (Z.add (Z.add (ac_sp F) S_V_OFF) 16) (Z.add (Z.add (ac_sp F) S_V_OFF) 24)) nil) m4 m5),
    forall (WM5 : wmono psegsS m4 m5),
    forall (u16p : Z),
    forall (u16v : Z),
    forall (KC : forall _ : N, MD PState bptr zt zobj Z),
    forall (d4 : dstate bptr zt zobj),
    forall (KbO : eq (d_out_bytes d4) (d_out_bytes d3)),
    forall (m6 : forall _ : bv 64, option (bv 8)),
    forall (y12 : bv 64),
    forall (MU6 : munch (cons (pair (Z.add (Z.add (ac_sp F) S_V_OFF) 16) (Z.add (Z.add (ac_sp F) S_V_OFF) 24)) nil) m5 m6),
    forall (WM6 : wmono psegsS m5 m6),
    forall (pc6 : Z),
    forall (d5 : dstate bptr zt zobj),
    forall (fl8 : Z),
    forall (K5O : eq (d_out_bytes d5) (d_out_bytes d4)),
    forall (FLR8 : and (Z.le 0 (Z.modulo fl8 7)) (Z.lt (Z.modulo fl8 7) 7)),
    forall (CAPR : and (Z.le 0 (Z.modulo u16v 16385)) (Z.lt (Z.modulo u16v 16385) 16385)),
    forall (NINR : and (Z.le 0 (zlength inb)) (Z.le (zlength inb) 8192)),
    forall (sp1 : bptr),
    forall (SA St : Z),
    forall (INs : In (pair (pair sp1 SA) St) (lib_arena LA4)),
    forall (PVA : eq pv (Z.add SA 16)),
    forall (PVE : Z.le (Z.add pv 112) (Z.add SA St)),
    forall (m7 : forall _ : bv 64, option (bv 8)),
    forall (MU7 : munch (cons (pair pv (Z.add pv 12)) (cons (pair (Z.add pv 24) (Z.add pv 36)) nil)) m6 m7),
    forall (WM7 : wmono psegsS m6 m7),
    forall (CN7 : rw_cells psegsS m7 pv (cons (C8 (Z_to_bv 64 (Z.add A1 16))) nil)),
    forall (CA7 : rw_cells psegsS m7 (Z.add pv 8) (cons (C4 (Z_to_bv 64 (zlength inb))) nil)),
    forall (CO7 : rw_cells psegsS m7 (Z.add pv 24) (cons (C8 (Z_to_bv 64 (Z.add A2 16))) nil)),
    forall (CC7 : rw_cells psegsS m7 (Z.add pv 32) (cons (C4 (Z_to_bv 64 (Z.modulo u16v 16385))) nil)),
    forall (PWS6 : eq (nthN slot (pws (set_pc c4 pc6)) 0) pv),
    forall (HN7 : rw_cells psegsS m7 (Z.add SPD 112) (cons (C8 (wz hnv)) nil)),
    forall (SIN7 : rw_cells psegsS m7 (Z.add PDSL_STATICS 8) (cons (C8 (Z_to_bv 64 (Z.add A1 16))) nil)),
    forall (SOUT7 : rw_cells psegsS m7 (Z.add PDSL_STATICS 16) (cons (C8 (Z_to_bv 64 (Z.add A2 16))) nil)),
    forall (loc7 : list (bv 8)),
    forall (FR7 : rw_cells psegsS m7 SPD (cons (CB 232 loc7) (map C8 sv))),
    forall (INB7 : bytes_at psegsS m7 (Z.add A1 16) (to_bytes inb)),
    forall (ds' : deflate_state),
    forall (zr : ZRet),
    forall (ECALL : eq (DeflateGz.deflate_gm (hd_lookup (zt_heads (d_t d5)) (ds_gzhead ds)) ds {| zc_input := inb; zc_avail_out := Z.modulo u16v 16385; zc_strm := z |} (Z.modulo fl8 7)) (pair ds' zr)),
    forall (MF4' : mf 0 d3 d4),
    forall (DI5 : dinv d5),
    forall (MF5' : mf 0 d4 d5),
    forall (SLOT5 : eq (nthN slot (d_h d5) h_empty) {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hnv |}),
    forall (LA7 LBL7 : list block),
    forall (MNL7 : MemInvScNL hp F d5 st2 m7 (set_pc c4 pc6) LA7 LBL7 (Z_to_bv 64 (zt_errno (d_t d5)))),
    forall (LR7 : librep m7 d5 (pws (set_pc c4 pc6)) LA7 LBL7),
    forall (RAE : eq (Z.modulo (bv_unsigned (Z_to_bv 64 S_DP_RET_DEFL)) 2) 0),
    forall (LOC0 : GzLocaleP.LOCALE_OK psegsS m (Z_to_bv 64 RATP)),
    forall (RM2 : d_alloc_n d + ARM_TICKS_MAX < 2^31),
    implM psegsS (bindD (ZArmsGen.hstore slot K_DEF (ZO_def (zr_strm zr) ds') (Z.lor hnv DEF_USED)) (fun _ : unit => bindD (znote ps_so set_so_ps (app (s "def_push wb=") (app (sdecZ (WB_OF hnv)) (app (s " flush=") (app (sdecZ (Z.modulo fl8 7)) (app (s " in=") (app (udecZ (zlength inb)) (app (s " cap=") (app (udecZ (Z.modulo u16v 16385)) (app (s " rc=") (app (sdecZ (zr_rc zr)) (app (s " left=") (app (udecZ (Z.sub (zlength inb) (zr_consumed zr))) nl))))))))))))) (fun _ : unit => bindD (zreport ps_so set_so_ps (s "def_push") (zr_rc zr) (zr_output zr)) (fun _ : unit => bindD (ZArmsGen.note_counters ps_so set_so_ps (zr_strm zr)) (fun _ : unit => bindD (ZArmsGen.note_msg ps_so set_so_ps (zr_strm zr)) (fun _ : unit => bindD (ZArmsD.keepD raw_malloc raw_free K_ZBUF (zr_output zr)) (fun _ : unit => ret (if orb (Z.eqb (zr_rc zr) Z_OK) (Z.eqb (zr_rc zr) Z_STREAM_END) then DSL_OK else DSL_LIBERR))))))) d5) st2 (arm_postS librep hp F 10 d m sv (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) (MS (mkR (Z_to_bv 64 S_DP_RET_DEFL) (Z_to_bv 64 SPD) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) y5 y6 y7 (Z_to_bv 64 (Z.add (ac_sp F) S_V_OFF)) (Z_to_bv 64 (zlength inb)) (Z_to_bv 64 pv) (Z_to_bv 64 (Z.modulo fl8 7)) y12 (Z_to_bv 64 (mv_frame_end c4)) w14 z15 z16 z17 (Z_to_bv 64 pv) s3 (Z_to_bv 64 (Z.modulo u16v 16385)) (Z_to_bv 64 (Z.modulo fl8 7)) s6 (Z_to_bv 64 S_DP_STATICS) s8 s9 s10 s11 z28 z29 z30 z31) FR2 (Z_to_bv 64 AddrPS.f_deflate) fc2 None m7 (seg_rom psegsS)).
  Proof using DPUSH HPUT KEEP KEEPFILE KILL LRC_CNT LR_BLKS LR_DEF_HN_SET LR_DEF_MSG LR_FRAME LR_HP_NONE LR_HP_SOME LR_SLOT_DEF LR_VM LR_WA LR_ZTINV MRF MSG NOTE REP TW.
    intros F d st a1 a2 a3 a4 a5 a6 s3 s6 s8 s9 s10 s11 sv m AOK c LSV SPD LA LBL V HP A16 ALO ALS AAB AB47 RM3 ESPD lo1 jh hi1 W3 slot hnv z ds d2 st2 FR2 fc2 m2 pv FC2 MF2 SLT HNR A1 A2 Y1 Y4 Z1 Z2 Z3 Z4 Z5 PRA inb d3 y5 y6 y7 z15 z16 z17 z28 z29 z30 z31 m4 c4 K34 MF34 ILEN IBY PR34 LA4 LBL4 HP4 PVP4 PVT4 no w14 m5 MU5 WM5 u16p u16v KC d4 KbO m6 y12 MU6 WM6 pc6 d5 fl8 K5O FLR8 CAPR NINR sp1 SA St INs PVA PVE m7 MU7 WM7 CN7 CA7 CO7 CC7 PWS6 HN7 SIN7 SOUT7 loc7 FR7 INB7 ds' zr ECALL MF4' DI5 MF5' SLOT5 LA7 LBL7 MNL7 LR7 RAE LOC0 RM2.
    try clearbody loc7. try clearbody lo1. try clearbody jh. try clearbody hi1. try clearbody W3. try clearbody fl8. try clearbody pc6.
    try clearbody d4. try clearbody KC. try clearbody u16p. try clearbody u16v.
    try clear AL AH.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    apply PA_fr_lib.implM_prefix'.
    rewrite <- PWS6.
    eapply (DPUSH F d5 st2 m7 (set_pc c4 pc6) LA7 LBL7 _ slot z ds hnv inb
              (u16v mod 16385) (fl8 mod 7) (A1 + 16) (A2 + 16) SPD (CB 232 loc7 :: map C8 sv)).
    1-4: first [ exact LR_SLOT_DEF | exact LR_BLKS | exact LR_ZTINV | exact LR_DEF_HN_SET ].
    1: exact AOK. 1: exact MNL7. 1: exact LR7. 1: exact DI5. 1: exact SLT. 1: exact SLOT5. 1: exact SIN7. 1: exact SOUT7.
    1: (clear - Y1 Y4 AH; lia). 1: (clear - Z1 Z4 AH; lia).
    1: (rewrite PWS6; unfold zs_curwR;
        change AddrPS.o_z_stream__next_in with 0; change AddrPS.o_z_stream__avail_in with 8;
        change AddrPS.o_z_stream__next_out with 24; change AddrPS.o_z_stream__avail_out with 32;
        rewrite Z.add_0_r; split; [exact CN7| split; [exact CA7| split; [exact CO7| exact CC7]]]).
    1: exact INB7. 1: exact IBY. 1: (clear - ILEN; lia). 1: (clear - CAPR; lia). 1: (clear - FLR8; lia).
    1: exact FR7.
    1: (cbn [cells_size csize]; rewrite cs_mapC8_10, LSV; clear - A16 ESPD; unfold SPD, S_DS_FRAME in *; lia).
    1: (clear - A16; unfold SPD, S_DS_FRAME in *; lia).
    1: (unfold SPD; lia).
    1: (clear - ALS; unfold DEFLATE_DEPTH_S, ARM_STACK_S in *; lia).
    1: reflexivity. 1: reflexivity. 1: exact RAE. 1: exact FC2.
    intros m8 t0'' t1'' t2'' a1'' a2'' a3'' a4'' a5'' a6'' a7'' t3'' t4'' t5'' t6'' fc8. rewrite ECALL. cbv beta iota.
    intros FC8 RCR CONR OUTR OUTB MNL8 LR8 CUR8 OUT8 CI8 CO8 FR8 PR78.
     
    rewrite (ret_pc_even S_DP_RET_DEFL) by (unfold S_DP_RET_DEFL; cbn; lia).
    rewrite PWS6.
    assert (HN8 : rw_cells psegsS m8 (SPD + 112) [C8 (wz hnv)]).
    { eapply (rw_cells_presS_keep10 F (fun _ => False) m7 m8);
        [exact HN7| exact PR78| unfold SPD; lia| cbn; clear - AAB AB47; unfold SPD, S_DS_FRAME, S_TR_FRAME in *; lia| intros a _ X; exact X]. }
    pose proof MNL8 as (V8 & REL8 & WF8 & CH8 & SCR8 & HP8 & C6B8 & AEF8 & SO8 & PAY8 & CFG8 & IB18 & IB28 & IB38 & ERR8 & UP8 & UR8
                        & SYS8 & SB8 & MEMI8 & ST8 & AUX8 & GZ8).
    lazymatch type of GZ8 with _ /\ _ => destruct GZ8 as [GZ8 ASTRm] | _ => idtac end.
    eapply (dw_s4 _ SPD (ac_sp F + S_V_OFF) hnv (Z_to_bv 64 (zr_rc zr)) m8 FR2 fc8).
    all: try exact MEMI8.
    all: try (unfold S_DP_HN_OFF; exact HN8).
    all: try (clear - HNR; lia).
    all: try (clear - AL ALO ALS A16 AAB AB47; unfold SPD, S_V_OFF, S_TR_FRAME, S_DS_FRAME, ARM_STACK_S in *; lia).
     
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.PA_lib.u8_pre_ofA hp F d5 st2 m8 (set_pc c4 pc6) LA7 LBL7 AOK V8 REL8 WF8 CH8 HP8 IB18 IB28 IB38)
      as (WFC8 & _ & _ & _).
    set (e'' := {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := Z.lor hnv DEF_USED |}) in *.
    set (Dt := sd_h d5 (set_nthN slot (d_h d5) e'')) in *.
    assert (NTHT : nthN slot (d_h Dt) h_empty = e'').
    { unfold Dt. rewrite d_h_sd_hS10, !nthN_nth, set_nthN_set_nth. apply nth_set_nth_same.
      rewrite (vw_h_len _ WF8). clear - SLT. lia. }
    assert (FIRST : forall j, (j < slot)%N -> h_kind (nthN j (d_h d5) h_empty) = h_kind e'' -> nthN j (pws (set_pc c4 pc6)) 0 <> pv).
    { intros j Hj Hk E.
      pose proof REL8 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HSR & _).
      pose proof (hs_rel_nth hp _ _ (N.to_nat j) h_empty (0, 0, 0) HSR ltac:(rewrite (vw_h_len _ WF8); clear - Hj SLT; lia)) as RJ.
      rewrite nthN_nth, H_hsetS.pws_nthS in E.
      destruct (nth (N.to_nat j) (mv_h (set_pc c4 pc6)) (0, 0, 0)) as [[kj pj] nj] eqn:ECJ. cbn in RJ, E.
      destruct RJ as (_ & HPJ & _ & _). subst pj.
      destruct (h_p (nth (N.to_nat j) (d_h d5) h_empty)) as [oj|] eqn:EOJ.
      - assert (EJ : nthN j (d_h Dt) h_empty = nthN j (d_h d5) h_empty).
        { unfold Dt. rewrite d_h_sd_hS10, !nthN_nth, set_nthN_set_nth, nth_set_nth_other by (clear - Hj; lia). reflexivity. }
        apply (LR_WA m8 Dt (pws (set_pc c4 pc6)) LA7 LBL7 j slot LR8 ltac:(clear - Hj SLT; lia) SLT ltac:(clear - Hj; lia)).
        + rewrite EJ, nthN_nth, EOJ. discriminate.
        + rewrite NTHT. cbn. discriminate.
        + intros (_ & f & Ef). rewrite NTHT in Ef. cbn in Ef. discriminate Ef.
        + rewrite PWS6, nthN_nth, H_hsetS.pws_nthS, ECJ. reflexivity.
      - apply (proj1 (LR_HP_NONE pv)) in HPJ. clear - HPJ PVP4. lia. }
    assert (HN256 : 0 <= Z.lor hnv DEF_USED < 2^64) by exact (lor256_u64S10 hnv HNR).
    assert (PVR8 : 0 <= pv < 2^64) by (clear - PVP4 PVT4 AH; lia).
    destruct (H_hsetS.hsetS_rel hp (ac_pay F) (ac_cfg F) d5 (set_pc c4 pc6) slot e'' pv (Z.lor hnv DEF_USED) REL8 WF8 WFC8 SLT
                PWS6 ltac:(rewrite SLOT5; reflexivity) FIRST ltac:(reflexivity) ltac:(cbn [h_p]; apply LR_HP_SOME; clear - PVP4 PVT4 AH; lia)
                PVR8 HN256 ltac:(unfold e''; cbn [h_kind]; unfold K_DEF; lia)) as (EH & REL9 & WFC9 & PWS9).
    change (h_kind e'') with 3 in EH, REL9, WFC9, PWS9.
     
    eapply (hsetS_287c _ (ac_sp F + S_V_OFF) (set_pc c4 pc6) pv (Z.lor hnv DEF_USED) m8 FR2 fc8).
    all: try exact V8.
    all: try exact WFC8.
    all: try exact MEMI8.
    all: try exact PVR8.
    all: try exact HN256.
    all: try (clear - AL ALO ALS A16 AAB AB47; unfold SPD, S_V_OFF, S_TR_FRAME, S_DS_FRAME, ARM_STACK_S, VSIZE in *; lia).
    intros h11 h13 h15 m9 MU9 WM9 MI9 V9. rewrite EH in V9.
    set (c9 := H_hsetS.hset_cS (set_pc c4 pc6) slot 3 pv (Z.lor hnv DEF_USED)) in *.
     
    assert (DIt : dinv Dt).
    { unfold Dt, e''. apply hstore_dinvS10; [exact DI5| reflexivity| unfold K_DEF; lia| exact HN256]. }
    assert (ST9 : stk psegsS m9 (ac_lo F) (ac_sp F)).
    { eapply stk_transport_disjoint; [exact ST8| exact MU9| exact WM9|]. cbn. unfold S_V_OFF in *. lia. }
    assert (PWS9' : pws c9 = pws (set_pc c4 pc6)) by exact PWS9.
    assert (LR8' : librep m8 Dt (pws c9) LA7 LBL7) by (rewrite PWS9'; exact LR8).
    assert (WB9 : Forall (fun iv : Z * Z => ac_lo F <= fst iv /\ snd iv <= ac_sp F + S_V_OFF + 648)
                    [(ac_sp F + S_V_OFF + 192, ac_sp F + S_V_OFF + 576)]).
    { constructor; [| constructor]. cbv beta. cbn [fst snd].
      clear - AL ALO ALS A16 AAB AB47. unfold SPD, S_V_OFF, S_TR_FRAME, S_DS_FRAME, ARM_STACK_S in *. lia. }
    assert (MC9 : MemInvSc librep hp F Dt st2 m9 c9).
    { eapply (MRF LR_FRAME LR_VM F d5 Dt st2 m8 m9 [(ac_sp F + S_V_OFF + 192, ac_sp F + S_V_OFF + 576)] (set_pc c4 pc6) c9 LA7 LBL7);
        first [ exact V8 | exact REL8 | exact WF8 | exact CH8 | exact SCR8 | exact HP8 | exact C6B8 | exact LR8' | exact AEF8
              | exact SO8 | exact PAY8 | exact CFG8 | exact IB18 | exact IB28 | exact IB38 | exact ERR8 | exact UP8 | exact UR8
              | exact SYS8 | exact SB8 | exact AUX8 | exact AOK | exact MU9 | exact WM9 | exact MI9 | exact ST9 | exact V9
              | exact REL9 | exact (di_wf _ DIt) | exact WB9
              | (subst c9; unfold H_hsetS.hset_cS; reflexivity)
              | (unfold Dt; reflexivity)
              | (try (lazymatch goal with |- _ /\ _ => split; [| exact ASTRm] end); intros i g Hi Hg; change (d_steps Dt) with (d_steps d5);
                 destruct (N.eq_dec i slot) as [->|NE]; [rewrite NTHT in Hg; cbn in Hg; discriminate|];
                 apply (GZ8 i g Hi); unfold Dt in Hg;
                 rewrite d_h_sd_hS10, !nthN_nth, set_nthN_set_nth, nth_set_nth_other in Hg by (clear - NE; lia);
                 rewrite nthN_nth; exact Hg) ]. }
     
    rewrite PWS6 in CUR8. unfold zs_curwR in CUR8. destruct CUR8 as (CUN8 & CUA8 & CUO8 & CUC8).
    change AddrPS.o_z_stream__avail_in with 8 in CUA8. change AddrPS.o_z_stream__avail_out with 32 in CUC8.
    assert (CA9 : rw_cells psegsS m9 (pv + 8) [C4 (Z_to_bv 64 (zlength inb - zr_consumed zr))]).
    { eapply rw_cells_transport; [exact CUA8| exact MU9| exact WM9|]. cbn.
      clear - PVT4 AL ALO ALS A16. unfold S_V_OFF, SPD, S_DS_FRAME, ARM_STACK_S in *. lia. }
    assert (CC9 : rw_cells psegsS m9 (pv + 32) [C4 (Z_to_bv 64 (u16v mod 16385 - zlength (zr_output zr)))]).
    { eapply rw_cells_transport; [exact CUC8| exact MU9| exact WM9|]. cbn.
      clear - PVT4 AL ALO ALS A16. unfold S_V_OFF, SPD, S_DS_FRAME, ARM_STACK_S in *. lia. }
    eapply (dw_s5 _ SPD (ac_sp F + S_V_OFF) (zlength inb) (u16v mod 16385) pv hnv (zr_rc zr) (zlength inb - zr_consumed zr)
              (u16v mod 16385 - zlength (zr_output zr)) (fl8 mod 7) m9 FR2 fc8).
    all: try exact MI9.
    all: try exact CA9.
    all: try exact CC9.
    all: try exact RCR.
    all: try (clear - HNR; lia).
    all: try (clear - PVP4; lia).
    all: try (clear - PVT4 AH; lia).
    all: try (clear - OUTR CAPR; pose proof (zlength_nonneg' (zr_output zr)); lia).
    all: try (clear - CAPR; lia).
    all: try (clear - CONR NINR; lia).
    apply evt_done.
     
    apply implMD_modify_bindS10. cbv beta. fold e''. fold Dt.
    assert (FR9 : rw_cells psegsS m9 SPD (CB 232 loc7 :: map C8 sv)).
    { eapply rw_cells_transport; [exact FR8| exact MU9| exact WM9|]. cbn [cells_size csize]. rewrite cs_mapC8_10, LSV. cbn.
      clear - AL ALO ALS A16 AAB AB47. unfold SPD, S_V_OFF, S_DS_FRAME, ARM_STACK_S, S_TR_FRAME in *. lia. }
     
    eapply implMD_bind.
    { pose proof (land255_rangeS10 hnv ltac:(clear - HNR; lia)) as WBR.
      eapply (NOTE librep hp LR_FRAME LR_VM TW F SPD Dt st2 m9 c9 ZF_def_push_wb _ _ S_FMT_DP_PUSH [] (CB 232 loc7 :: map C8 sv));
        [ exact AOK | exact MC9 | exact FR9
        | cbn [cells_size csize]; rewrite cs_mapC8_10, LSV; clear - A16; unfold SPD, S_DS_FRAME in *; lia
        | clear - A16; unfold SPD, S_DS_FRAME in *; lia
        | unfold SPD; lia
        | clear - ALS; unfold S_VNOTE_DEPTH, ARM_STACK_S in *; lia
        | cbn [u64s map app]; apply bytes_at_nil; clear - AL ALO ALS A16 AAB AB47; unfold SPD, S_DS_FRAME, ARM_STACK_S, S_TR_FRAME in *; lia
        | vm_compute; reflexivity
        | idtac
        | unfold nl; apply A10_zlines.zline_def_push;
          clear - WBR FLR8 NINR CAPR RCR CONR; unfold WB_OF, WB_BIAS in *; lia
        | vm_compute; reflexivity
        | apply (push_lineS10_len (WB_OF hnv) (fl8 mod 7) (zlength inb) (u16v mod 16385) (zr_rc zr) (zlength inb - zr_consumed zr))
        | apply (push_lineS10_bytes (WB_OF hnv) (fl8 mod 7) (zlength inb) (u16v mod 16385) (zr_rc zr) (zlength inb - zr_consumed zr))
        | unfold zlength; cbn [length Z.of_nat]; clear - AL ALO ALS A16; unfold SPD, S_V_OFF, S_DS_FRAME, ARM_STACK_S in *; lia
        | change (d_out_bytes Dt) with (d_out_bytes d5);
          pose proof K34 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & K3O & _);
          pose proof (mf_out_bytes _ _ _ MF2) as OB2;
          rewrite K5O, KbO, K3O;
          clear - OB2 RM3; try unfold ARM_OUT_MAX in *; try unfold ARM_NOTES_MAX in *;
          try unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseM.GZCLOSE_TICKS_S in *; lia
        | exact FC8 ].
      cbn [Pf_iface.args_static Pf_iface.arg_static app]; unfold WB_OF, WB_BIAS;
        repeat split; try (clear - WBR FLR8 NINR CAPR RCR CONR; lia);
        first [ apply unsigned_lit; clear - WBR FLR8 NINR CAPR RCR CONR; lia
              | rewrite Z_to_bv_unsigned; try unfold bv_wrap; change (bv_modulus 64) with (2^64); apply mod64_mod32S10 ]. }
    cbv beta. intros [] d10 st10 ms10 PO10.
    destruct PO10 as (w0a & w1a & w2a & w3a & w4a & w5a & w6a & w7a & w8a & w9a & w10a & w11a & w12a & w13a & w14a
                      & FR10 & fc10 & m10 & -> & FC10 & Ed10
                      & MC10 & FRc10 & PR10 & MU10 & WM10).
    cbn [snd] in Ed10. subst d10. cbn [snd] in MC10.
    rewrite (ret_pc_even S_DP_RET_NOTE) by (unfold S_DP_RET_NOTE; cbn; lia).
     
    assert (SO10 : rw_cells psegsS m10 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]).
    { eapply rw_cells_transport; [eapply rw_cells_transport; [exact CO8| exact MU9| exact WM9|]| exact MU10| exact WM10|];
        cbn; clear - AL ALO ALS A16 AAB AB47; cbv [PDSL_STATICS] in *; unfold SPD, S_V_OFF, S_DS_FRAME, ARM_STACK_S, S_TR_FRAME in *; lia. }
    pose proof MC10 as (LA10 & LBL10 & V10 & REL10 & WF10 & CH10 & SCR10 & HP10 & C6B10 & LR10 & AEF10 & SO10b & PAY10 & CFG10
                        & IB110 & IB210 & IB310 & ERR10 & UP10 & UR10 & SYS10 & SB10 & MEMI10 & ST10 & AUX10 & GZ10).
    lazymatch goal with |- context [?cp - (?cp - ?x)] => replace (cp - (cp - x)) with x by (clear; lia) end.
     
    apply PA_fr_lib.implM_prefix'.
    eapply (dw_s6 _ SPD (ac_sp F + S_V_OFF) (zr_rc zr) (A2 + 16) (zlength (zr_output zr)) m10 FR10 fc10).
    all: try exact MEMI10.
    all: try (unfold S_DP_STATICS; exact SO10).
    all: try (clear - Z1 Z4 AH; lia).
    all: lazymatch goal with |- word => exact (Z_to_bv 64 0) | _ => idtac end.
    assert (NTHT' : nthN slot (d_h Dt) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def (zr_strm zr) ds'); h_n := Z.lor hnv DEF_USED |})
      by exact NTHT.
    assert (DtO : d_out_bytes Dt = d_out_bytes d5) by reflexivity.
    assert (DtP : d_pc Dt = d_pc d5 /\ d_fe Dt = d_fe d5) by (split; reflexivity).
    pose proof (hstore_mf0S10 _ _ _ (set_nthN slot (d_h d5) e'') MF5') as MFh. change (mf 0 d5 Dt) in MFh.
    change (A2 + 16400 <= AddrPS.img_lo \/ AddrPS.img_hi <= A2) in Z5.
     
    exact (defpush10_notes_tail F d st a1 a2 a3 a4 a5 a6 s8 s9 s10 s11 sv m AOK c LSV LA LBL V HP A16 ALO ALS AAB AB47 RM3 lo1 hi1 slot hnv d2 st2 m2 pv MF2 SLT A2 Z1 Z2 Z3 Z4 Z5 PRA inb d3 m4 c4 K34 MF34 PR34 LA4 LBL4 HP4 PVP4 PVT4 m5 MU5 WM5 u16p u16v KC d4 KbO m6 MU6 WM6 pc6 d5 fl8 K5O CAPR sp1 SA St INs PVA PVE m7 MU7 WM7 PWS6 loc7 ds' zr MF4' MF5' m8 RCR OUTR OUTB e'' Dt OUT8 PR78 WF8 c9 m9 MU9 WM9 DIt PWS9' st10 w0a w1a w2a w8a w9a w10a w11a w12a w13a w14a FR10 fc10 m10 FC10 MC10 FRc10 PR10 MU10 SO10 WF10 NTHT' DtO DtP MFh LOC0 RM2).
     
  Qed.

   
   
  Theorem defpush10_S_A : arm_stmtSx zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 10%N.
  Proof using DPUSH HPUT KEEP KEEPFILE KILL LRC_CELLS LRC_CNT LRC_FRAME LR_BLKS LR_DEF_HN_SET LR_DEF_MSG LR_FA_READY LR_FRAME LR_HP_NONE LR_HP_NZ LR_HP_SOME LR_KINDS LR_SLOT_DEF LR_VM LR_WA LR_ZSTRM LR_ZTINV MRF MSG NOTE REP STAGE TW WD Z10S.
    unfold arm_stmtSx.
    intros F d st ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
           AOK [c MI] DI ROOM NB0 LSV SVC LOC -> -> FC FS GR XK.
    pose proof XK as (_ & _ & LOC0).
    pose proof MI as (LA & LBL & V & REL & WF & CH & SCR & HP & C6B & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR
                      & SYS & SB & MEMI & ST & AUX & GZ).
    pose proof AOK as (A16 & ALO & ALS & AAB & AB47 & INB & PKC).
    pose proof ROOM as (RM1 & RM2 & RM3).
    set (SPD := ac_sp F - S_DS_FRAME) in *.
    change (dtD_step (zlib_targetSP zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd) 10%N d) with (zstepS 10%N d).
    rewrite Z10S. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_def_push_r2.
    rewrite <- S10_ENTRY_arm. unfold wz in *.
    pose proof (@ATOP_lo rc) as AL.
    assert (ESPD : SPD + S_DS_FRAME = ac_sp F) by (subst SPD; lia).
     
    pose proof (rw_cells_split_CB psegsS m SPD [] 232 loc [] [112; 8; 112]%nat ltac:(exact LOC) ltac:(reflexivity)) as FS0.
    cbn [mk_CB_cells app] in FS0.
    lazymatch type of FS0 with rw_cells _ _ _ (CB 112 ?b1 :: CB 8 ?b2 :: CB 112 ?b3 :: _) =>
      set (lo1 := b1) in FS0; set (jh := b2) in FS0; set (hi1 := b3) in FS0 end.
    pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) FS0) as [FLO FR1]. cbn [cells_size csize Nat.add] in FR1.
    pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) FR1) as [FHN FHB]. cbn [cells_size csize Nat.add] in FHB.
    clear FS0 FR1.
    replace (SPD + Z.of_nat 112) with (SPD + 112) in FHN by lia.
    replace (SPD + Z.of_nat 112 + Z.of_nat 8) with (SPD + 120) in FHB by lia.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.P_stage.rw_cells_CB8_C8 m (SPD + 112) jh FHN) as FHN8.
     
    apply PA_fr_lib.implM_prefix'.
    eapply (dw_s0 _ SPD (le_bytes_to_word jh) m FR fc).
    all: try (unfold S_DP_HN_OFF; exact FHN8).
    all: try exact MEMI.
    all: try (unfold SPD, S_DS_FRAME, S_TR_FRAME, ARM_STACK_S in *; clear - A16 ALO ALS AAB AB47 AL; lia).
    intros m3 MU3 WM3 MI3 HN3. unfold S_DP_HN_OFF in MU3, HN3 |- *.
     
    set (W3 := [(SPD + 112, SPD + 112 + 8)]) in MU3.
    assert (LOC3 : GzLocaleP.LOCALE_OK psegsS m3 (Z_to_bv 64 RATP)).
    { eapply (LocalePresS.LOCALE_OK_munchS W3 (SPD + 112) (SPD + 120) m m3 MU3 WM3);
        [subst W3; apply Forall_cons; [cbn; lia | apply Forall_nil]
        | unfold SPD, S_DS_FRAME, S_TR_FRAME, ARM_STACK_S in *; clear - A16 ALO ALS AAB AB47 AL; lia
        | exact LOC0]. }
    assert (WB3 : PA_fr_lib.wbelow W3 (ac_lo F) (ac_sp F + S_V_OFF + 648)).
    { subst W3. repeat constructor; cbn; unfold SPD, ARM_STACK_S, S_DS_FRAME, S_V_OFF in *; lia. }
    assert (ST3 : stk psegsS m3 (ac_lo F) (ac_sp F)).
    { destruct (stk_split psegsS m (ac_lo F) (SPD + 112) (ac_sp F) ST ltac:(unfold SPD, ARM_STACK_S, S_DS_FRAME in *; lia)) as [SL SR].
      destruct (stk_split psegsS m (SPD + 112) (SPD + 120) (ac_sp F) SR ltac:(unfold SPD, S_DS_FRAME in *; lia)) as [_ SR2].
      assert (S1 : stk psegsS m3 (ac_lo F) (SPD + 112)).
      { eapply stk_transport_disjoint; [exact SL| exact MU3| exact WM3|]. subst W3. cbn. lia. }
      assert (S2 : stk psegsS m3 (SPD + 112) (SPD + 120)).
      { pose proof (stk_of_rw_cells psegsS m3 _ _ HN3) as X.
        assert (E8 : SPD + 112 + Z.of_nat (cells_size [C8 (Z_to_bv 64 0)]) = SPD + 120) by (cbn; lia).
        rewrite E8 in X. exact X. }
      assert (S3 : stk psegsS m3 (SPD + 120) (ac_sp F)).
      { eapply stk_transport_disjoint; [exact SR2| exact MU3| exact WM3|]. subst W3. cbn. lia. }
      eapply (stk_merge psegsS m3 _ (SPD + 112)); [exact S1| |unfold SPD, S_DS_FRAME, ARM_STACK_S in *; lia].
      eapply (stk_merge psegsS m3 _ (SPD + 120)); [exact S2| exact S3| unfold SPD, S_DS_FRAME, ARM_STACK_S in *; lia]. }
    assert (V3 : VAT psegsS m3 (ac_sp F + S_V_OFF) c).
    { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU3| exact WM3|].
      rewrite vcells_size. subst W3. unfold SPD, S_V_OFF, S_DS_FRAME in *. cbn. lia. }
    assert (MC3 : MemInvSc librep hp F d st m3 c).
    { eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d d st m m3 W3 c c);
        first [ exact AOK | exact MI | exact MU3 | exact WM3 | exact WB3 | exact MI3 | exact ST3 | exact V3 | exact REL | exact WF
              | reflexivity | apply Z.le_refl ]. }
    assert (LO3 : rw_cells psegsS m3 SPD [CB 112 lo1]).
    { eapply rw_cells_transport; [exact FLO| exact MU3| exact WM3|]. subst W3. cbn. lia. }
    assert (HB3 : rw_cells psegsS m3 (SPD + 120) [CB 112 hi1]).
    { eapply rw_cells_transport; [exact FHB| exact MU3| exact WM3|]. subst W3. cbn. lia. }
    lazymatch type of SVC with rw_cells _ _ ?A _ => assert (SV3 : rw_cells psegsS m3 A (map C8 sv)) end.
    { eapply rw_cells_transport; [exact SVC| exact MU3| exact WM3|]. subst W3. cbn. unfold S_DS_SAVES_OFF. lia. }
     
    apply evt_done.
    eapply implMD_bind.
    { assert (WDD : WD_DEPTH_S <= ARM_STACK_S) by (vm_compute; discriminate).
      eapply (WD LR_FRAME LR_VM LR_KINDS LR_HP_NZ LR_FA_READY KILL HPUT F SPD [CB 112 lo1] d st m3 c (SPD + 112)).
      all: first [ exact AOK | exact MC3 | exact LO3 | exact DI | exact FC | exact RM1
                 | (right; split; [unfold SPD, S_DS_FRAME in *; lia|];
                    split; [unfold SPD, S_DS_SAVES_OFF, S_DS_FRAME in *; lia|];
                    split; [cbn [cells_size csize]; lia|];
                    split; [unfold SPD, S_DS_FRAME in *; clear - A16; lia|];
                    exists (Z_to_bv 64 0); exact HN3)
                 | (cbn [cells_size csize]; unfold SPD, S_DS_FRAME in *; lia)
                 | (unfold SPD, S_DS_FRAME; clear - A16; lia)
                 | (unfold SPD; lia)
                 | (unfold ARM_STACK_S in *; lia)
                 | (unfold ZD_TICKS_S, ARM_TICKS_MAX in *; lia)
                 | (unfold ARM_OUT_MAX, ARM_NOTES_MAX in *; lia)
                 | exact LOC3
                 | (clear - RM2; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseM.GZCLOSE_TICKS_S, ARM_TICKS_MAX in *; lia) ]. }
    cbv beta. intros w d2 st2 ms2 PO2.
    destruct PO2 as (u0 & u1 & u2 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & u3 & u4 & u5 & u6 & FR2 & fc2 & m2 & c2 & pv & -> & FC2 & MC2 & FRM2
                     & PR2 & DI2 & MF2 & HNW & WRES).
    rewrite (ret_pc_even S_DP_RET_WANT) by (unfold S_DP_RET_WANT; cbn; lia).
     
    unfold DslPrimD.tget. apply PA_fr_lib.implMD_pure_bind. cbn [fst snd].
    unfold wz in *.
     
    pose proof MC2 as (LA2 & LBL2 & V2 & REL2 & WF2 & CH2 & SCR2 & HP2 & C6B2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB12 & IB22 & IB32 & ERR2
                       & UP2 & UR2 & SYS2 & SB2 & MEMI2 & ST2 & AUX2 & GZ2).
    pose proof SCR2 as (TIN & TOUT & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & SCC & J1 & J2 & J3).
    pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) SCC) as [SIN SCC2]. cbn [cells_size csize Nat.add] in SCC2.
    pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) SCC2) as [SOUT _].
    replace (PDSL_STATICS + 8 + Z.of_nat 8) with (PDSL_STATICS + 16) in SOUT by lia.
    clear SCC2.
    assert (IN1L : In (p1, A1, 8208) (ac_lb F ++ LA2 ++ LBL2)).
    { apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; right; right; right; left; reflexivity. }
    assert (IN2L : In (p2, A2, 16400) (ac_lb F ++ LA2 ++ LBL2)).
    { apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; right; right; left; reflexivity. }
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP2 IN1L) as (Y1 & Y2 & Y3 & Y4 & Y5). cbn in Y1, Y2, Y3, Y4, Y5.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP2 IN2L) as (Z1 & Z2 & Z3 & Z4 & Z5). cbn in Z1, Z2, Z3, Z4, Z5.
    pose proof (@ATOP_hi rc) as AH.
    assert (PVR : 0 <= pv < 2^64).
    { destruct w as [[[[slot hnv] z] ds]|]; [destruct WRES as (X & _); lia| rewrite WRES; lia]. }
     
    apply PA_fr_lib.implM_prefix'.
    eapply (dw_s1 _ SPD pv (A1 + 16) (A2 + 16) m2 FR2 fc2).
    all: try exact PVR.
    all: try exact MEMI2.
    all: try (unfold S_DP_STATICS; exact SIN).
    all: try (unfold S_DP_STATICS; exact SOUT).
    all: try (clear - Y1 Y4 AH; lia).
    all: try (clear - Z1 Z4 AH; lia).
     
    intros PV0.
    destruct w as [[[[slot hnv] z] ds]|]; [destruct WRES as (X & _); exfalso; clear - X PV0; lia|].
    apply evt_done. cbn beta iota zeta. apply implMD_ret. apply evt_done.
     
    destruct (HNW ltac:(clear - ALO ALS AL; unfold ARM_STACK_S in *; lia)) as (wh & HN2 & _).
    assert (HB2 : rw_cells psegsS m2 (SPD + 120) [CB 112 hi1]).
    { eapply (rw_cells_presS_keep10 F (hnWinOS F (SPD + 112)) m3 m2);
        [exact HB3| exact PR2| unfold SPD; lia| cbn; clear - AAB AB47; unfold SPD, S_DS_FRAME, S_TR_FRAME in *; lia|].
      intros a Ha [X|[_ X]]; cbn in Ha; unfold winVS, SPD, S_V_OFF, S_DS_FRAME in *; lia. }
    assert (SV2 : rw_cells psegsS m2 (SPD + S_DS_SAVES_OFF) (map C8 sv)).
    { eapply (rw_cells_presS_keep10 F (hnWinOS F (SPD + 112)) m3 m2);
        [exact SV3| exact PR2| unfold SPD, S_DS_SAVES_OFF; lia
        | rewrite cs_mapC8_10, LSV; clear - AAB AB47; unfold SPD, S_DS_SAVES_OFF, S_DS_FRAME, S_TR_FRAME in *; lia|].
      intros a Ha [X|[_ X]]; rewrite cs_mapC8_10, LSV in Ha; unfold winVS, SPD, S_V_OFF, S_DS_SAVES_OFF, S_DS_FRAME in *; lia. }
    assert (LB2 : rw_cells psegsS m2 SPD ([] ++ [CB 112 lo1; C8 wh; CB 112 hi1] ++ [])).
    { cbn [app]. apply (proj2 (rw_cells_app psegsS _ _ [_] _)). split; [exact FRM2|]. cbn [cells_size csize].
      change (Z.of_nat 112) with 112. apply (proj2 (rw_cells_app psegsS _ _ [_] _)). split; [exact HN2|]. cbn [cells_size csize].
      change (Z.of_nat 8) with 8. replace (SPD + 112 + 8) with (SPD + 120) by lia. exact HB2. }
    pose proof (rw_cells_merge psegsS m2 _ [] _ [] LB2) as LB2'. cbn [app cells_size csize Nat.add] in LB2'.
    assert (PRA : presS F (winArmS F) m m2).
    { eapply PA_fr_lib.presS_trans.
      - eapply (presS_store10 F st (LA ++ LBL) m m3 (winArmS F) (SPD + 112) (SPD + 112 + 8));
          [exact HP| exact AOK| unfold SPD; lia| exact MU3| exact WM3|].
        intros a Ha. right. unfold winDS, S_DS_SAVES_OFF. subst SPD. lia.
      - eapply presS_mono10; [| exact PR2]. intros a [X|[_ X]]; [left; exact X| right; unfold winDS, S_DS_SAVES_OFF; subst SPD; lia]. }
    assert (AF2 : arm_frame d d2) by (eapply mf_arm_frame; [exact MF2| vm_compute; discriminate]).
    unfold arm_postS. cbv beta iota.
    exists (Z_to_bv 64 S_DP_RET_WANT), u0, u1, u2, (Z_to_bv 64 (ac_sp F + S_V_OFF)), (Z_to_bv 64 pv), q1, q2, q3, q4, q5, q6, q7,
      s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, u3, u4, u5, u6, FR2, fc2, m2.
    eexists.
    split; [rewrite <- S10_EXIT_depi; unfold wz, DSL_SKIP; reflexivity|].
    split; [exact FC2|].
    split; [unfold DSL_SKIP; lia|].
    split; [exists c2; exact MC2|].
    split; [exact SV2|].
    split; [exact LB2'|].
    split; [exact PRA|].
    exact AF2.
     
    intros PNZ INZ ONZ.
    destruct w as [[[[slot hnv] z] ds]|]; [| exfalso; apply PNZ; exact WRES].
    destruct WRES as (PVP & SLT & HNR & SLOT & PWS).
    assert (PRA : presS F (winArmS F) m m2).
    { eapply PA_fr_lib.presS_trans.
      - eapply (presS_store10 F st (LA ++ LBL) m m3 (winArmS F) (SPD + 112) (SPD + 112 + 8));
          [exact HP| exact AOK| unfold SPD; lia| exact MU3| exact WM3|].
        intros a Ha. right. unfold winDS, S_DS_SAVES_OFF. subst SPD. lia.
      - eapply presS_mono10; [| exact PR2]. intros a [X|[_ X]]; [left; exact X| right; unfold winDS, S_DS_SAVES_OFF; subst SPD; lia]. }
    rewrite TIN, TOUT. cbn [andb negb].
    apply evt_done.
    eapply implMD_bind.
    { eapply (STAGE F d2 st2 m2 c2 SPD (A1 + 16) 0%nat K_RAW FR2 fc2).
      all: first [ exact AOK | exact MC2 | exact DI2 | (left; reflexivity) | lia
                 | (unfold S_DP_STATICS in *; exact SIN)
                 | (clear - Y1 Y4 AH; lia)
                 | (unfold SPD, S_DS_FRAME; clear - A16; lia)
                 | (unfold SPD; lia)
                 | (unfold STAGE_DEPTHP, ARM_STACK_S in *; lia) ]. }
    cbv beta. intros inb d3 st3 ms3 PO3. unfold stageP_post in PO3. cbv beta iota in PO3.
    destruct PO3 as (y5 & y6 & y7 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & z28 & z29 & z30 & z31 & m4 & c4 & -> & -> & MC4 & EH4
                     & EA4 & K34 & MF34 & DI4 & ILEN & IBY & INB4 & MU4 & WM4 & PR34).
    rewrite (ret_pc_even S_DP_RET_STAGE) by (unfold S_DP_RET_STAGE; cbn; lia).
    change (Z.of_N (scr_cap 0)) with 8192 in ILEN, MU4.
    unfold STAGE_DEPTHP in MU4.
    assert (PWS4 : pws c4 = pws c2) by (unfold pws; rewrite EH4; reflexivity).
     
    destruct (HNW ltac:(clear - ALO ALS AL; unfold ARM_STACK_S in *; lia)) as (wh & HN2 & WHE). cbv beta iota in WHE. subst wh.
    assert (HB2 : rw_cells psegsS m2 (SPD + 120) [CB 112 hi1]).
    { eapply (rw_cells_presS_keep10 F (hnWinOS F (SPD + 112)) m3 m2);
        [exact HB3| exact PR2| unfold SPD; lia| cbn; clear - AAB AB47; unfold SPD, S_DS_FRAME, S_TR_FRAME in *; lia|].
      intros a Ha [X|[_ X]]; cbn in Ha; unfold winVS, SPD, S_V_OFF, S_DS_FRAME in *; lia. }
    assert (SV2 : rw_cells psegsS m2 (SPD + S_DS_SAVES_OFF) (map C8 sv)).
    { eapply (rw_cells_presS_keep10 F (hnWinOS F (SPD + 112)) m3 m2);
        [exact SV3| exact PR2| unfold SPD, S_DS_SAVES_OFF; lia
        | rewrite cs_mapC8_10, LSV; clear - AAB AB47; unfold SPD, S_DS_SAVES_OFF, S_DS_FRAME, S_TR_FRAME in *; lia|].
      intros a Ha [X|[_ X]]; rewrite cs_mapC8_10, LSV in Ha; unfold winVS, SPD, S_V_OFF, S_DS_SAVES_OFF, S_DS_FRAME in *; lia. }
    assert (FLO4 : rw_cells psegsS m4 SPD [CB 112 lo1]).
    { eapply rw_cells_transport; [exact FRM2| exact MU4| exact WM4|]. cbn.
      clear - Y1 Y2 Y3 Y4 Y5 AH AL ALO ALS A16. unfold SPD, S_V_OFF, S_DS_FRAME, ARM_STACK_S in *. lia. }
    assert (HN4 : rw_cells psegsS m4 (SPD + 112) [C8 (wz hnv)]).
    { eapply rw_cells_transport; [exact HN2| exact MU4| exact WM4|]. cbn.
      clear - Y1 Y2 Y3 Y4 Y5 AH AL ALO ALS A16. unfold SPD, S_V_OFF, S_DS_FRAME, ARM_STACK_S in *. lia. }
    assert (HB4 : rw_cells psegsS m4 (SPD + 120) [CB 112 hi1]).
    { eapply rw_cells_transport; [exact HB2| exact MU4| exact WM4|]. cbn.
      clear - Y1 Y2 Y3 Y4 Y5 AH AL ALO ALS A16. unfold SPD, S_V_OFF, S_DS_FRAME, ARM_STACK_S in *. lia. }
    assert (SV4 : rw_cells psegsS m4 (SPD + S_DS_SAVES_OFF) (map C8 sv)).
    { eapply rw_cells_transport; [exact SV2| exact MU4| exact WM4|]. cbn. rewrite cs_mapC8_10, LSV.
      clear - Y1 Y2 Y3 Y4 Y5 AH AL ALO ALS A16 AAB AB47. unfold SPD, S_V_OFF, S_DS_FRAME, S_DS_SAVES_OFF, ARM_STACK_S, S_TR_FRAME in *. lia. }
     
    pose proof MC4 as (LA4 & LBL4 & V4 & REL4 & WF4 & CH4 & SCR4 & HP4 & C6B4 & LR4 & AEF4 & SO4 & PAY4 & CFG4 & IB14 & IB24 & IB34 & ERR4
                       & UP4 & UR4 & SYS4 & SB4 & MEMI4 & ST4 & AUX4 & GZ4).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.PA_lib.u8_pre_ofA hp F d3 st2 m4 c4 LA4 LBL4 AOK V4 REL4 WF4 CH4 HP4 IB14 IB24 IB34) as (WFC4 & PRE4 & PPOS4 & PTOP4).
    pose proof REL4 as (G1 & G2 & G3 & G4 & G5 & Grest).
     
    pose proof K34 as (_ & _ & _ & K3H & _).
    assert (HPS4 : h_p (nthN slot (d_h d3) h_empty) = Some (ZO_def z ds)) by (rewrite K3H, SLOT; reflexivity).
    assert (PV4 : nthN slot (pws c4) 0 = pv) by (rewrite PWS4; exact PWS).
    destruct (LRC_CELLS F d3 st2 m4 c4 slot z ds AOK MC4 SLT HPS4) as (PVP4 & PVT4 & ni & ai & no & ao & CUR4).
    rewrite PV4 in PVP4, PVT4, CUR4.
    apply PA_fr_lib.implM_prefix'.
    unfold wz.
    eapply (dw_s2 _ SPD (zlength inb) m4 FR2 fc2).
    eapply evt_cut; [eapply (P_u16_u64.P_dsl_u16_spec (ac_sp F + S_V_OFF) c4 (to_bytes (d_prog d3)) m4);
                     [exact V4| rewrite G1; unfold u8ro; exact PAY4| exact MEMI4| exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.P_stage.opnd_of_u8_pre' _ _ _ PRE4)]|].
    intros ms5 PO5. unfold P_u16_u64.P_dsl_u16_post in PO5.
    destruct PO5 as (w11 & w12 & w13 & w14 & m5 & -> & MU5 & WM5 & MI5 & V5 & PB5).
    rewrite (ret_pc_even S_DP_RET_U16) by (unfold S_DP_RET_U16; cbn; lia).
    set (u16v := fst (P_u16_u64.u16_fun (mv_frame_end c4) (to_bytes (d_prog d3)) (mv_pc c4))) in *.
    set (u16p := snd (P_u16_u64.u16_fun (mv_frame_end c4) (to_bytes (d_prog d3)) (mv_pc c4))) in *.
     
    apply evt_done.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.PA_lib.implMD_run_bind _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD.A26D.boundedD SC_OUT));
      [intros st0; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD.A26D.dsl_bounded_run|].
    cbv beta zeta.
    lazymatch goal with |- context [bindD (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_choice 7) ?K] => set (KC := K) end.
    apply PA_fr_lib.implM_prefix'.
     
    pose proof (vat_cells10 _ _ _ V5) as (VP5 & VPC5 & VFE5).
    rewrite set_pc_pc10 in VPC5. rewrite set_pc_fe10 in VFE5. rewrite set_pc_prog10 in VP5.
    pose proof PRE4 as (_ & _ & _ & _ & PL4 & PCFE4 & FEPL4 & _ & _).
    pose proof (P_u16_u64.u16_bounds (mv_frame_end c4) (to_bytes (d_prog d3)) (mv_pc c4) PCFE4) as [U16R PC1R].
    fold u16v in U16R. fold u16p in PC1R.
    assert (PLR : mv_prog_len c4 = zlength (d_prog d3)).
    { rewrite <- PL4. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.ModelInv.length_to_bytes. reflexivity. }
    pose proof PRE4 as (PR4a & PR4b & PR4c & PR4d & _ & _ & _ & PR4h & PR4i).
     
    pose proof (bounded_simS10 hp (ac_pay F) (ac_cfg F) d3 c4 REL4 WF4) as (OCV & RELb & WFb & Kb).
    fold u16v in OCV. fold u16p in RELb.
    set (d4 := snd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD.A26D.boundedD SC_OUT d3)) in *.
     
    pose proof Kb as (KbP & KbC & KbF & KbH & KbT & KbA & KbB & KbS & KbN & KbO & KbW & KbD & KbTE).
    assert (ST5 : stk psegsS m5 (ac_lo F) (ac_sp F)).
    { eapply stk_transport_disjoint; [exact ST4| exact MU5| exact WM5|]. cbn. unfold S_V_OFF in *. lia. }
    assert (MC5 : MemInvSc librep hp F d4 st2 m5 (set_pc c4 u16p)).
    { eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d3 d4 st2 m4 m5
                [(ac_sp F + S_V_OFF + 16, ac_sp F + S_V_OFF + 24)] c4 (set_pc c4 u16p));
        first [ exact AOK | exact MC4 | exact MU5 | exact WM5 | exact MI5 | exact ST5 | exact V5 | exact RELb | exact WFb
              | (apply Z.eq_le_incl; symmetry; apply prstep_steps10P; exact (bounded_prstepS10 SC_OUT d3))
              | (destruct c4; reflexivity)
              | assumption
              | (repeat constructor; cbn; unfold S_V_OFF, ARM_STACK_S, S_DS_FRAME in *; lia) ]. }
    pose proof (wf_pc _ WFC4) as WPC4. pose proof (wf_frame_end _ WFC4) as WFE4. unfold zu64 in WPC4, WFE4.
     
    eapply (dw_s3x _ (ac_sp F + S_V_OFF) u16v (set_pc c4 u16p) (to_bytes (d_prog d3)) m5 FR2 fc2).
    all: rewrite ?set_pc_pc10, ?set_pc_fe10, ?set_pc_prog10.
    all: try exact U16R.
    all: try exact MI5.
    all: try exact VP5.
    all: try exact VPC5.
    all: try exact VFE5.
    all: try exact PB5.
    all: try (clear - WPC4 WFE4 PC1R; lia).
    all: try (clear - PR4h; lia).
    all: try (rewrite PL4; clear - FEPL4; lia).
    all: try (clear - AL ALO ALS A16 AAB AB47; unfold SPD, S_V_OFF, S_TR_FRAME, S_DS_FRAME, ARM_STACK_S in *; lia).
    all: try (clear - G1 PTOP4 PL4 PLR AL ALO ALS A16; rewrite G1; unfold SPD, S_V_OFF, S_DS_FRAME, ARM_STACK_S in *; lia).
    intros m6 y11 y12 MU6 WM6 MI6 VP6 VPC6 PB6.
     
    apply evt_done.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.PA_lib.implMD_run_bind _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD.A26D.choiceD 7));
      [intros st0; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD.A26D.dsl_choice_run|].
    cbv beta zeta.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD.A26D.choiceD.
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD.A26D.u8D d4) as [bch d5] eqn:EU5. cbn [fst snd N.eqb].
    pose proof (PA_model.u8_sim hp (ac_pay F) (ac_cfg F) d4 (set_pc c4 u16p) RELb WFb) as S5. rewrite EU5 in S5. cbn [fst snd] in S5.
    destruct S5 as (BV & REL5 & WF5 & K45).
    assert (PG4 : d_prog d4 = d_prog d3) by (destruct Kb as (X & _); exact X).
    rewrite PG4 in BV. subst bch.
    set (pc6 := P_aflag.u8_pc (set_pc c4 u16p)) in *.
    set (fl8 := P_aflag.u8_val (set_pc c4 u16p) (to_bytes (d_prog d3))) in *.
    rewrite set_pc_set_pcS10 in REL5.
     
    assert (VAT6 : VAT psegsS m6 (ac_sp F + S_V_OFF) (set_pc c4 pc6)).
    { rewrite <- (set_pc_set_pcS10 c4 u16p pc6). eapply vat_set_pcS10; [exact V5| exact MU6| exact WM6| exact VPC6]. }
    pose proof K45 as (K5P & K5C & K5F & K5H & K5T & K5A & K5B & K5S & K5N & K5O & K5W & K5D & K5TE).
    assert (ST6 : stk psegsS m6 (ac_lo F) (ac_sp F)).
    { eapply stk_transport_disjoint; [exact ST5| exact MU6| exact WM6|]. cbn. unfold S_V_OFF in *. lia. }
    assert (MC6 : MemInvSc librep hp F d5 st2 m6 (set_pc c4 pc6)).
    { eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d4 d5 st2 m5 m6
                [(ac_sp F + S_V_OFF + 16, ac_sp F + S_V_OFF + 24)] (set_pc c4 u16p) (set_pc c4 pc6));
        first [ exact AOK | exact MC5 | exact MU6 | exact WM6 | exact MI6 | exact ST6 | exact VAT6 | exact REL5 | exact WF5
              | (apply Z.eq_le_incl; symmetry; apply prstep_steps10P;
                 pose proof (PA_model.u8D_prstep d4) as X; rewrite EU5 in X; exact X)
              | (destruct c4; reflexivity)
              | assumption
              | (repeat constructor; cbn; unfold S_V_OFF, ARM_STACK_S, S_DS_FRAME in *; lia) ]. }
     
    assert (MU46 : munch [(ac_sp F + S_V_OFF + 16, ac_sp F + S_V_OFF + 24)] m4 m6) by (eapply munch_trans; [exact MU5| exact MU6]).
    assert (WM46 : wmono psegsS m4 m6) by (eapply wmono_trans; [exact WM5| exact WM6]).
    unfold zs_curwR in CUR4. destruct CUR4 as (CN4 & CA4 & CO4 & CC4).
    change AddrPS.o_z_stream__next_in with 0 in CN4. rewrite Z.add_0_r in CN4.
    change AddrPS.o_z_stream__avail_in with 8 in CA4.
    change AddrPS.o_z_stream__next_out with 24 in CO4.
    change AddrPS.o_z_stream__avail_out with 32 in CC4.
    assert (CN6 : rw_cells psegsS m6 pv [C8 ni]).
    { eapply rw_cells_transport; [exact CN4| exact MU46| exact WM46|]. cbn.
      clear - PVT4 AL ALO ALS A16. unfold S_V_OFF, SPD, S_DS_FRAME, ARM_STACK_S in *. lia. }
    assert (CA6 : rw_cells psegsS m6 (pv + 8) [C4 ai]).
    { eapply rw_cells_transport; [exact CA4| exact MU46| exact WM46|]. cbn.
      clear - PVT4 AL ALO ALS A16. unfold S_V_OFF, SPD, S_DS_FRAME, ARM_STACK_S in *. lia. }
    assert (CO6 : rw_cells psegsS m6 (pv + 24) [C8 no]).
    { eapply rw_cells_transport; [exact CO4| exact MU46| exact WM46|]. cbn.
      clear - PVT4 AL ALO ALS A16. unfold S_V_OFF, SPD, S_DS_FRAME, ARM_STACK_S in *. lia. }
    assert (CC6 : rw_cells psegsS m6 (pv + 32) [C4 ao]).
    { eapply rw_cells_transport; [exact CC4| exact MU46| exact WM46|]. cbn.
      clear - PVT4 AL ALO ALS A16. unfold S_V_OFF, SPD, S_DS_FRAME, ARM_STACK_S in *. lia. }
     
    assert (SIN6 : rw_cells psegsS m6 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16))]).
    { eapply rw_cells_transport; [eapply rw_cells_transport; [exact SIN| exact MU4| exact WM4|]| exact MU46| exact WM46|].
      all: cbn; clear - Y1 Y2 Y3 Y4 Y5 AH AL ALO ALS A16 PVT4; unfold PDSL_STATICS, S_V_OFF, SPD, S_DS_FRAME, ARM_STACK_S in *.
      all: lia. }
    assert (SOUT6 : rw_cells psegsS m6 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]).
    { eapply rw_cells_transport; [eapply rw_cells_transport; [exact SOUT| exact MU4| exact WM4|]| exact MU46| exact WM46|].
      all: cbn; clear - Y1 Y2 Y3 Y4 Y5 Z1 Z2 Z3 Z4 Z5 AH AL ALO ALS A16 PVT4; unfold PDSL_STATICS, S_V_OFF, SPD, S_DS_FRAME, ARM_STACK_S in *.
      all: lia. }
     
    assert (FLR8 : 0 <= fl8 mod 7 < 7) by (apply Z.mod_pos_bound; lia).
    assert (CAPR : 0 <= u16v mod 16385 < 16385) by (apply Z.mod_pos_bound; lia).
    assert (NINR : 0 <= zlength inb <= 8192) by (pose proof (zlength_nonneg' inb); lia).
     
    destruct (LR_ZSTRM m4 d3 (pws c4) LA4 LBL4 slot (ZO_def z ds) LR4 SLT HPS4 ltac:(left; eauto)) as (sp1 & SA & St & INs & PVA & PVE).
    rewrite PV4 in PVA, PVE.
    assert (INsL : In (sp1, SA, St) (ac_lb F ++ LA4 ++ LBL4)).
    { apply in_or_app; right; apply in_or_app; left. apply in_lib_arena10. exact INs. }
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP4 INsL) as (Q1 & Q2 & Q3 & Q4 & Q5). cbn in Q1, Q2, Q3, Q4, Q5.
    apply PA_fr_lib.implM_prefix'.
    eapply (dw_s3b _ SPD pv (zlength inb) (u16v mod 16385) (fl8 mod 7) (A1 + 16) (A2 + 16) ni ai no ao m6 FR2 fc2).
    all: try (clear - Q1 Q2 Q3 Q4 Q5 PVA; cbv [S_DP_STATICS] in *; lia).
    all: try exact MI6.
    all: try exact FLR8.
    all: try exact CN6.
    all: try exact CA6.
    all: try exact CO6.
    all: try exact CC6.
    all: try (unfold S_DP_STATICS; exact SIN6).
    all: try (unfold S_DP_STATICS; exact SOUT6).
    all: try (clear - PVP4; lia).
    all: try (clear - PVT4 AH; lia).
    all: try (clear - CAPR; lia).
    all: try (clear - NINR; lia).
    all: try (clear - Y1 Y4 AH; lia).
    all: try (clear - Z1 Z4 AH; lia).
    intros m7 MU7 WM7 MI7 CN7 CA7 CO7 CC7.
     
    assert (PWS6 : nthN slot (pws (set_pc c4 pc6)) 0 = pv) by (destruct c4; exact PV4).
    assert (HPS5 : h_p (nthN slot (d_h d5) h_empty) = Some (ZO_def z ds)) by (rewrite K5H, KbH; exact HPS4).
    assert (MC7 : MemInvSc librep hp F d5 st2 m7 (set_pc c4 pc6)).
    { eapply (LRC_FRAME F d5 st2 m6 m7 (set_pc c4 pc6) slot z ds
                (Z_to_bv 64 (A1 + 16)) (Z_to_bv 64 (zlength inb)) (Z_to_bv 64 (A2 + 16)) (Z_to_bv 64 (u16v mod 16385))
                AOK MC6 SLT HPS5); [| exact WM7| exact MI7|].
      - rewrite PWS6. unfold cur_ivlsR. eapply munch_weaken; [| exact MU7]. unfold sub_fp. cbn [outside].
        change AddrPS.o_z_stream__next_in with 0. change AddrPS.o_z_stream__avail_in with 8.
        change AddrPS.o_z_stream__next_out with 24. change AddrPS.o_z_stream__avail_out with 32.
        intros x Hx. clear - Hx. lia.
      - rewrite PWS6. unfold zs_curwR.
        change AddrPS.o_z_stream__next_in with 0. change AddrPS.o_z_stream__avail_in with 8.
        change AddrPS.o_z_stream__next_out with 24. change AddrPS.o_z_stream__avail_out with 32.
        rewrite Z.add_0_r. split; [exact CN7| split; [exact CA7| split; [exact CO7| exact CC7]]]. }
     
    assert (FLO7 : rw_cells psegsS m7 SPD [CB 112 lo1]).
    { eapply rw_cells_transport; [eapply rw_cells_transport; [exact FLO4| exact MU46| exact WM46|]| exact MU7| exact WM7|];
        cbn; clear - PVT4 AL ALO ALS A16; unfold S_V_OFF, SPD, S_DS_FRAME, ARM_STACK_S in *; lia. }
    assert (HN7 : rw_cells psegsS m7 (SPD + 112) [C8 (wz hnv)]).
    { eapply rw_cells_transport; [eapply rw_cells_transport; [exact HN4| exact MU46| exact WM46|]| exact MU7| exact WM7|];
        cbn; clear - PVT4 AL ALO ALS A16; unfold S_V_OFF, SPD, S_DS_FRAME, ARM_STACK_S in *; lia. }
    assert (HB7 : rw_cells psegsS m7 (SPD + 120) [CB 112 hi1]).
    { eapply rw_cells_transport; [eapply rw_cells_transport; [exact HB4| exact MU46| exact WM46|]| exact MU7| exact WM7|];
        cbn; clear - PVT4 AL ALO ALS A16; unfold S_V_OFF, SPD, S_DS_FRAME, ARM_STACK_S in *; lia. }
    assert (SV7 : rw_cells psegsS m7 (SPD + S_DS_SAVES_OFF) (map C8 sv)).
    { eapply rw_cells_transport; [eapply rw_cells_transport; [exact SV4| exact MU46| exact WM46|]| exact MU7| exact WM7|];
        cbn; rewrite ?cs_mapC8_10, ?LSV; clear - PVT4 AL ALO ALS A16 AAB AB47;
        unfold S_V_OFF, SPD, S_DS_FRAME, S_DS_SAVES_OFF, ARM_STACK_S, S_TR_FRAME in *; lia. }
    assert (SIN7 : rw_cells psegsS m7 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16))]).
    { eapply rw_cells_transport; [exact SIN6| exact MU7| exact WM7|]. cbn. clear - Q1 Q2 Q3 Q4 Q5 PVA. cbv [PDSL_STATICS] in *. lia. }
    assert (SOUT7 : rw_cells psegsS m7 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]).
    { eapply rw_cells_transport; [exact SOUT6| exact MU7| exact WM7|]. cbn. clear - Q1 Q2 Q3 Q4 Q5 PVA. cbv [PDSL_STATICS] in *. lia. }
     
    assert (LB7 : rw_cells psegsS m7 SPD ([] ++ [CB 112 lo1; C8 (wz hnv); CB 112 hi1] ++ [])).
    { cbn [app]. apply (proj2 (rw_cells_app psegsS _ _ [_] _)). split; [exact FLO7|]. cbn [cells_size csize].
      change (Z.of_nat 112) with 112. apply (proj2 (rw_cells_app psegsS _ _ [_] _)). split; [exact HN7|]. cbn [cells_size csize].
      change (Z.of_nat 8) with 8. replace (SPD + 112 + 8) with (SPD + 120) by lia. exact HB7. }
    pose proof (rw_cells_merge psegsS m7 _ [] _ [] LB7) as LB7'. cbn [app cells_size csize Nat.add] in LB7'.
    set (loc7 := cells_bytes [CB 112 lo1; C8 (wz hnv); CB 112 hi1]) in LB7'.
    assert (FR7 : rw_cells psegsS m7 SPD (CB 232 loc7 :: map C8 sv)).
    { change (CB 232 loc7 :: map C8 sv) with ([CB 232 loc7] ++ map C8 sv).
      apply (proj2 (rw_cells_app psegsS _ _ [_] _)). split; [exact LB7'|]. cbn [cells_size csize].
      change (Z.of_nat 232) with S_DS_SAVES_OFF. exact SV7. }
     
    pose proof SCR4 as (TIN4 & TOUT4 & T34 & T44 & LA04 & p14 & p24 & p34 & p44 & A14 & A24 & A34 & A44 & j14 & j24 & j34
                        & ELA4 & SCC4 & J14 & J24 & J34).
    pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) SCC4) as [SI4' _].
    assert (SIN4 : rw_cells psegsS m4 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16))]).
    { eapply rw_cells_transport; [exact SIN| exact MU4| exact WM4|].
      cbn; clear - Y1 Y2 Y3 Y4 Y5 AH AL ALO ALS A16 PVT4; unfold PDSL_STATICS, S_V_OFF, SPD, S_DS_FRAME, ARM_STACK_S in *; lia. }
    assert (IN14 : In (p14, A14, 8208) (ac_lb F ++ LA4 ++ LBL4)).
    { apply in_or_app; right; apply in_or_app; left; rewrite ELA4; apply in_or_app; right.
      right; right; right; left; reflexivity. }
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP4 IN14) as (R141 & R142 & R143 & R144 & R145).
    cbn in R141, R142, R143, R144, R145.
    assert (EA1 : A14 + 16 = A1 + 16).
    { apply (rw_cells_C8_lit_eqS10 _ _ _ _ SI4' SIN4); [clear - R141 R144 AH; lia| clear - Y1 Y4 AH; lia]. }
    assert (EA1' : A14 = A1) by (clear - EA1; lia). subst A14.
    pose proof (lib_scr_sepS10 st2 (ac_lb F) LA4 LBL4 LA04 m4 _ _ _ _ (sp1, SA, St) (p14, A1, 8208) HP4 ELA4 INs
                  ltac:(right; right; left; reflexivity)) as SEPI.
    cbn [blk_addr blk_size fst snd] in SEPI.
    assert (INB7 : bytes_at psegsS m7 (A1 + 16) (to_bytes inb)).
    { eapply bytes_at_transport; [eapply bytes_at_transport; [exact INB4| exact MU46|]| exact MU7|];
        rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.ModelInv.length_to_bytes; cbn.
      - clear - Y1 Y2 Y3 Y4 Y5 AH AL ALO ALS A16 NINR. unfold zlength in NINR. unfold S_V_OFF, SPD, S_DS_FRAME, ARM_STACK_S in *. lia.
      - clear - SEPI PVA PVE NINR. unfold zlength in NINR. lia. }
     
    apply evt_done.
    unfold KC. cbv beta.
    apply implMD_hd_getS10. cbv beta.
    rewrite OCV.
    pose proof (P_aflag.u8_val_range (set_pc c4 u16p) (to_bytes (d_prog d3))) as FL8R. fold fl8 in FL8R.
    rewrite (def_flushes_mod7S10 fl8 FL8R).
    lazymatch goal with |- context [DeflateGz.deflate_gm ?g ?s ?cl ?f] =>
      destruct (DeflateGz.deflate_gm g s cl f) as [ds' zr] eqn:ECALL end.
    cbv beta iota zeta.
     
    assert (PC3 : d_pc d3 <= d_fe d3) by (clear - MF34; pose proof (mf_pc _ _ _ MF34); pose proof (mf_fe _ _ _ MF34); lia).
    pose proof (bounded_prstepS10 SC_OUT d3) as PS34. fold d4 in PS34.
    pose proof (PA_model.u8D_prstep d4) as PS45. rewrite EU5 in PS45. cbn [snd] in PS45.
    pose proof (PA_model.prstep_dinv _ _ PS34 PC3 DI4) as DI4'.
    pose proof (PA_model.prstep_mf _ _ PS34 PC3) as MF4'.
    assert (PC4 : d_pc d4 <= d_fe d4) by (clear - MF4' PC3; pose proof (mf_pc _ _ _ MF4'); pose proof (mf_fe _ _ _ MF4'); lia).
    pose proof (PA_model.prstep_dinv _ _ PS45 PC4 DI4') as DI5.
    pose proof (PA_model.prstep_mf _ _ PS45 PC4) as MF5'.
     
    assert (SLOT5 : nthN slot (d_h d5) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hnv |})
      by (rewrite K5H, KbH, K3H; exact SLOT).
    destruct (proj1 (MemInvSc_NL librep hp F d5 st2 m7 (set_pc c4 pc6)) MC7) as (LA7 & LBL7 & MNL7 & LR7).
    assert (RAE : bv_unsigned (Z_to_bv 64 S_DP_RET_DEFL) mod 2 = 0) by (vm_compute; reflexivity).
     
    exact (defpush10_deflate_tail F d st a1 a2 a3 a4 a5 a6 s3 s6 s8 s9 s10 s11 sv m AOK c LSV LA LBL V HP A16 ALO ALS AAB AB47 RM3 ESPD lo1 jh hi1 W3 slot hnv z ds d2 st2 FR2 fc2 m2 pv FC2 MF2 SLT HNR A1 A2 Y1 Y4 Z1 Z2 Z3 Z4 Z5 PRA inb d3 y5 y6 y7 z15 z16 z17 z28 z29 z30 z31 m4 c4 K34 MF34 ILEN IBY PR34 LA4 LBL4 HP4 PVP4 PVT4 no w14 m5 MU5 WM5 u16p u16v KC d4 KbO m6 y12 MU6 WM6 pc6 d5 fl8 K5O FLR8 CAPR NINR sp1 SA St INs PVA PVE m7 MU7 WM7 CN7 CA7 CO7 CC7 PWS6 HN7 SIN7 SOUT7 loc7 FR7 INB7 ds' zr ECALL MF4' DI5 MF5' SLOT5 LA7 LBL7 MNL7 LR7 RAE LOC0 RM2).
     
  Qed.

   
  Theorem S_A10_proof : S_A10.S_A10_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof using BK10S BKK10S MPS10 DPUSH HPUT KEEP KEEPFILE KILL LRC_CELLS LRC_CNT LRC_FRAME LR_BLKS LR_DEF_HN_SET LR_DEF_MSG LR_FA_READY LR_FRAME LR_HP_NONE LR_HP_NZ LR_HP_SOME LR_KINDS LR_SLOT_DEF LR_VM LR_WA LR_ZSTRM LR_ZTINV MRF MSG NOTE REP STAGE TW WD Z10S. exact (S_A10_of_core defpush10_S_A). Qed.
End Arm10S.
