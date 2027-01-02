(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Deflate.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_fmts Printf_lines Printf_zfmts Printf_zconvs.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require MonadX.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import F_printf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD ZArmsGen BudLift BlkLift DinvKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseM ZHooksS ZHooksSFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCloseS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import kill_stmtSU hput_siteSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import stage_consts_r2 stage_sitePSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require PA_fr_lib PA_lib PA_model PA_minv PA_hnO U_u8 H_u16 H_bounded A26_sim A26_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require keep_capSU LawTsysSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Common.PrintfL Require Printf_zlines12.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require U_u16_SU U_u16_SU_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require compressBound_seg_r2 dsl_flag_spec_r2 keep_siteOSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZcStmtDU ZcStmtDUE USpPres PA_minvR.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzLocaleP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require LocalePresSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_A01_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_A01.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import report_siteGPSU note_siteGSU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

Lemma S1_EXIT_depi : SU_DEPI = (addr! (AddrUS.f_dsl_step + 0x2d90)).
Proof. reflexivity. Qed.

Lemma cs_mapC8_U1 : forall l : list word, cells_size (map C8 l) = (8 * length l)%nat.
Proof. induction l as [|x l IH]; cbn [map cells_size csize]; [reflexivity|]. rewrite IH. cbn [length]. lia. Qed.

 
Lemma rw_cells_presS_keepU1 : forall {rc : runConstT} F (Wn : Z -> Prop) m m' A cs,
  rw_cells psegsUS m A cs -> presSU F Wn m m' -> ac_sp F - SU_DS_FRAME <= A -> A + Z.of_nat (cells_size cs) <= 2^64 ->
  (forall a, A <= a < A + Z.of_nat (cells_size cs) -> ~ Wn a) -> rw_cells psegsUS m' A cs.
Proof.
  intros rc F Wn m m' A cs [[Hwf HB] HW0] PR LoA HiA NW. split; [split; [exact Hwf|]|].
  - destruct HB as (B0 & B1 & B2). split; [exact B0|]. split; [exact B1|]. intros i Hi.
    rewrite <- (B2 i Hi). unfold mrd. rewrite cells_bytes_length in Hi, B1 by exact Hwf.
    destruct (PR (A + Z.of_nat i) ltac:(lia) ltac:(left; split; [lia| apply NW; lia])) as [E _]. rewrite E. reflexivity.
  - destruct HW0 as (W0 & W1 & W2). split; [exact W0|]. split; [exact W1|]. intros i Hi.
    destruct (PR (A + i) ltac:(lia) ltac:(left; split; [lia| apply NW; lia])) as [_ X]. apply X. apply W2. exact Hi.
Qed.

 
Lemma presS_storeU1 : forall {rc : runConstT} F st (L : list block) m m' (W : Z -> Prop) l h,
  RHEAP st (ac_lb F ++ L) m -> suactx_ok F -> ac_sp F - SU_DS_FRAME <= l ->
  munch [(l, h)] m m' -> wmono psegsUS m m' -> (forall a, l <= a < h -> W a) ->
  presSU F W m m'.
Proof.
  intros rc F st L m m' W l h HP AOK SPL MU WM HW a Ha HC.
  pose proof AOK as (A16 & ALO & ALS & AAB & AB47 & INB & PKC). pose proof (@ATOP_lo rc) as AL. unfold ARM_STACK_SU in ALS.
  split; [| intros X; apply WM; exact X].
  apply MU. rewrite wa_unsigned by lia. cbn. split; [| exact I]. intros Hin.
  unfold pclientSU, GLOBALS_TOP in HC. destruct HC as [[H1 H2]|[HC|[HC _]]].
  - exact (H2 (HW a Hin)).
  - destruct HC as (b & Hb & Hr).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact Hb)) as (Q1 & _ & _ & Q4 & _). lia.
  - lia.
Qed.

 
Lemma presS_storeU1g : forall {rc : runConstT} F st (L : list block) m0 m m' (W : Z -> Prop) l h,
  RHEAP st (ac_lb F ++ L) m0 -> suactx_ok F -> ac_sp F - SU_DS_FRAME <= l ->
  munch [(l, h)] m m' -> wmono psegsUS m m' -> (forall a, l <= a < h -> W a) ->
  presSU F W m m'.
Proof.
  intros rc F st L m0 m m' W l h HP AOK SPL MU WM HW a Ha HC.
  pose proof AOK as (A16 & ALO & ALS & AAB & AB47 & INB & PKC). pose proof (@ATOP_lo rc) as AL. unfold ARM_STACK_SU in ALS.
  split; [| intros X; apply WM; exact X].
  apply MU. rewrite wa_unsigned by lia. cbn. split; [| exact I]. intros Hin.
  unfold pclientSU, GLOBALS_TOP in HC. destruct HC as [[H1 H2]|[HC|[HC _]]].
  - exact (H2 (HW a Hin)).
  - destruct HC as (b & Hb & Hr).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact Hb)) as (Q1 & _ & _ & Q4 & _). lia.
  - lia.
Qed.

 
Lemma presS_monoU1 : forall {rc : runConstT} F (W W' : Z -> Prop) m m', (forall a, W a -> W' a) -> presSU F W m m' -> presSU F W' m m'.
Proof.
  intros rc F W W' m m' HW P a Ha HC. apply P; [exact Ha|].
  destruct HC as [[H1 H2]|HC]; [left; split; [exact H1| intros X; apply H2; apply HW; exact X]| right; exact HC].
Qed.

 

Lemma vat_cellsU1 : forall m vA v, VAT psegsUS m vA v ->
  rw_cells psegsUS m vA [C8 (Z_to_bv 64 (mv_prog v))] /\ rw_cells psegsUS m (vA + 16) [C8 (Z_to_bv 64 (mv_pc v))] /\
  rw_cells psegsUS m (vA + 32) [C8 (Z_to_bv 64 (mv_frame_end v))].
Proof.
  intros m vA v H. unfold VAT, vcells, vcells_lo in H. cbn [app] in H.
  pose proof (proj1 (rw_cells_app psegsUS _ _ [_] _) H) as [P0 H1]. cbn [cells_size csize Nat.add] in H1.
  pose proof (proj1 (rw_cells_app psegsUS _ _ [_] _) H1) as [_ H2]. cbn [cells_size csize Nat.add] in H2.
  pose proof (proj1 (rw_cells_app psegsUS _ _ [_] _) H2) as [P16 H3]. cbn [cells_size csize Nat.add] in H3.
  pose proof (proj1 (rw_cells_app psegsUS _ _ [_] _) H3) as [_ H4]. cbn [cells_size csize Nat.add] in H4.
  pose proof (proj1 (rw_cells_app psegsUS _ _ [_] _) H4) as [P32 _].
  replace (vA + Z.of_nat 8 + Z.of_nat 8) with (vA + 16) in P16 by lia.
  replace (vA + Z.of_nat 8 + Z.of_nat 8 + Z.of_nat 8 + Z.of_nat 8) with (vA + 32) in P32 by lia.
  split; [exact P0|]. split; [exact P16| exact P32].
Qed.
 
Lemma vat_set_pcSU1 : forall m m' vA v x, VAT psegsUS m vA v -> munch [(vA + 16, vA + 24)] m m' -> wmono psegsUS m m' ->
  rw_cells psegsUS m' (vA + 16) [C8 (Z_to_bv 64 x)] -> VAT psegsUS m' vA (set_pc v x).
Proof.
  intros m m' vA v x H MU WM PC.
  unfold VAT, vcells, vcells_lo in *. cbn [app] in *.
  pose proof (proj1 (rw_cells_app psegsUS _ _ [_; _] _) H) as [H01 Hr]. cbn [cells_size csize Nat.add] in Hr.
  pose proof (proj1 (rw_cells_app psegsUS _ _ [_] _) Hr) as [_ Hrest]. cbn [cells_size csize Nat.add] in Hrest.
  apply (proj2 (rw_cells_app psegsUS _ _ [_; _] _)). split.
  - destruct v; cbn in *. eapply rw_cells_transport; [exact H01| exact MU| exact WM|]. cbn. lia.
  - cbn [cells_size csize Nat.add]. apply (proj2 (rw_cells_app psegsUS _ _ [_] _)). split.
    + replace (vA + Z.of_nat 16) with (vA + 16) by lia. destruct v; exact PC.
    + cbn [cells_size csize Nat.add]. destruct v; cbn in *.
      eapply rw_cells_transport; [exact Hrest| exact MU| exact WM|]. cbn. lia.
Qed.
 
Lemma rw_cells_C8_eqSU1 : forall m A (x y : word), rw_cells psegsUS m A [C8 x] -> rw_cells psegsUS m A [C8 y] -> x = y.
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
Lemma rw_cells_C8_lit_eqSU1 : forall m A x y, rw_cells psegsUS m A [C8 (Z_to_bv 64 x)] -> rw_cells psegsUS m A [C8 (Z_to_bv 64 y)] ->
  0 <= x < 2^64 -> 0 <= y < 2^64 -> x = y.
Proof.
  intros m A x y R1 R2 X Y. pose proof (rw_cells_C8_eqSU1 _ _ _ _ R1 R2) as E. apply (f_equal bv_unsigned) in E.
  rewrite !unsigned_lit in E by lia. exact E.
Qed.
 
Lemma nodup_split_neSU1 : forall {A B} (f : A -> B) (l1 l2 : list A) x y,
  List.NoDup (map f (l1 ++ l2)) -> In x l1 -> In y l2 -> f x <> f y.
Proof.
  intros A B f l1. induction l1 as [|a l1 IH]; intros l2 x y ND Hx Hy; [contradiction|].
  cbn [map app] in ND. inversion ND as [|? ? NIN ND']; subst.
  destruct Hx as [<-|Hx].
  - intros E. apply NIN. rewrite E. apply in_map. apply in_or_app. right. exact Hy.
  - apply (IH l2 x y); [exact ND'| exact Hx| exact Hy].
Qed.
Lemma lib_arena4_SU1 : forall (LA0 : list block) b4 b3 b2 b1, lib_arena (LA0 ++ [b4; b3; b2; b1]) = LA0 ++ [b4].
Proof.
  intros LA0 b4 b3 b2 b1. unfold lib_arena. rewrite length_app. cbn [length].
  replace (length LA0 + 4 - 3)%nat with (length LA0 + 1)%nat by lia.
  rewrite firstn_app, firstn_all2 by lia. replace (length LA0 + 1 - length LA0)%nat with 1%nat by lia. reflexivity.
Qed.
Lemma lib_scr_sepSU1 {rc : runConstT} : forall st (LB LA LBL LA0 : list block) m b4 b3 b2 b1 sb b,
  RHEAP st (LB ++ LA ++ LBL) m -> LA = LA0 ++ [b4; b3; b2; b1] -> In sb (lib_arena LA) -> In b [b3; b2; b1] ->
  blk_addr sb + blk_size sb <= blk_addr b \/ blk_addr b + blk_size b <= blk_addr sb.
Proof.
  intros st LB LA LBL LA0 m b4 b3 b2 b1 sb b HP ELA Hsb Hb.
  pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND.
  assert (NDA : List.NoDup (map blk_id LA)).
  { rewrite !map_app in ND. apply NoDup_app_remove_l in ND. apply NoDup_app_remove_r in ND. exact ND. }
  rewrite ELA, lib_arena4_SU1 in Hsb.
  assert (NE : blk_id sb <> blk_id b).
  { apply (nodup_split_neSU1 blk_id (LA0 ++ [b4]) [b3; b2; b1] sb b); [| exact Hsb| exact Hb].
    rewrite <- app_assoc. cbn [app]. rewrite <- ELA. exact NDA. }
  apply (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP); [| | exact NE].
  - apply in_or_app. right. apply in_or_app. left. rewrite ELA.
    replace (LA0 ++ [b4; b3; b2; b1]) with ((LA0 ++ [b4]) ++ [b3; b2; b1]) by (rewrite <- app_assoc; reflexivity).
    apply in_or_app. left. exact Hsb.
  - apply in_or_app. right. apply in_or_app. left. rewrite ELA.
    replace (LA0 ++ [b4; b3; b2; b1]) with ((LA0 ++ [b4]) ++ [b3; b2; b1]) by (rewrite <- app_assoc; reflexivity).
    apply in_or_app. right. exact Hb.
Qed.
Lemma in_lib_arenaU1 : forall (LA : list block) x, In x (lib_arena LA) -> In x LA.
Proof. intros LA x H. unfold lib_arena in H. rewrite <- (firstn_skipn (length LA - 3) LA). apply in_or_app. left. exact H. Qed.
 
Lemma presS_curSU1 : forall {rc : runConstT} F st (LA LBL : list block) m0 m m' sb pv (ivs : list (Z * Z)),
  RHEAP st (ac_lb F ++ LA ++ LBL) m0 -> suactx_ok F -> In sb LA ->
  blk_addr sb <= pv -> pv + 112 <= blk_addr sb + blk_size sb ->
  munch ivs m m' -> wmono psegsUS m m' -> Forall (fun iv : Z * Z => pv <= fst iv /\ snd iv <= pv + 112) ivs ->
  presSU F (winVSU F) m m'.
Proof.
  intros rc F st LA LBL m0 m m' sb pv ivs HP AOK Hs S1 S2 MU WM FI a Ha HC.
  pose proof AOK as (A16 & ALO & ALS & AAB & AB47 & INB & PKC). pose proof (@ATOP_lo rc) as AL. unfold ARM_STACK_SU in ALS.
  assert (HsL : In sb (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hs).
  pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HsL) as (R1 & R2 & R3 & R4 & R5).
  assert (G1 : AddrUS.img_lo <= PRELRO_LO) by (vm_compute; discriminate).
  assert (G2 : GLOBALS_TOP <= AddrUS.img_hi) by (vm_compute; discriminate).
  split; [| intros X; apply WM; exact X].
  apply MU. rewrite wa_unsigned by lia.
  assert (OUT : forall x, (x < pv \/ pv + 112 <= x) -> outside ivs x).
  { intros x Hx. clear MU. induction ivs as [|[l h] ivs IH]; cbn; [exact I|]. inversion FI as [|iv W' F1 F2]; subst. cbn in F1.
    split; [lia| apply IH; exact F2]. }
  unfold pclientSU in HC. destruct HC as [[H1 H2]|[HC|[HC NU]]].
  - apply OUT. right. unfold SU_DS_FRAME in *. lia.
  - destruct HC as (b & Hb & Hr).
    assert (HbL : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact Hb).
    pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND.
    assert (NE : blk_id b <> blk_id sb)
      by (apply (nodup_split_neSU1 blk_id (ac_lb F) (LA ++ LBL) b sb ND Hb); apply in_or_app; left; exact Hs).
    destruct (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP HbL HsL NE); apply OUT; lia.
  - apply OUT. lia.
Qed.
Lemma set_pc_pcU1 : forall (v : vmc) x, mv_pc (set_pc v x) = x.
Proof. intros [] x. reflexivity. Qed.
Lemma set_pc_feU1 : forall (v : vmc) x, mv_frame_end (set_pc v x) = mv_frame_end v.
Proof. intros [] x. reflexivity. Qed.
Lemma set_pc_progU1 : forall (v : vmc) x, mv_prog (set_pc v x) = mv_prog v.
Proof. intros [] x. reflexivity. Qed.

 
 

Lemma vnote_d_S_out_bytesSU1 : forall l (d : DS), d_out_bytes (vnote_d_SU true l d) = d_out_bytes d + zlength l.
Proof. intros l d. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d. destruct (d_terse d); [| match goal with |- context [if ?b then _ else _] => destruct b end]; reflexivity. Qed.
Lemma mod64_mod32SU1 : forall x, (x mod 2^64) mod 2^32 = x mod 2^32.
Proof. intros x. rewrite <- Znumtheory.Zmod_div_mod; [reflexivity| lia| lia| exists (2^32); reflexivity]. Qed.

Lemma vnote_ob_stepSU1 : forall l (D : DS), zlength l <= 239 -> d_out_bytes (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d true l D) <= d_out_bytes D + 239.
Proof.
  intros l D HL. assert (E : d_out_bytes (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d true l D) = d_out_bytes D + zlength l)
    by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d; destruct (d_terse D); [| match goal with |- context [if ?b then _ else _] => destruct b end]; reflexivity).
  rewrite E. lia.
Qed.

Lemma implMD_modify_bindSU1 : forall {B} (f : DS -> DS) (k : unit -> MD PState bptr DslZlibS.zt DslZlibS.zobj B) (d : DS) st Q ms,
  implM psegsUS (k tt (f d)) st Q ms -> implM psegsUS (bindD (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.modify f) k d) st Q ms.
Proof.
  intros B f k d st Q ms H0. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.modify.
  eapply implMD_bind with (Q1 := fun p s' ms' => p = (tt, f d) /\ s' = st /\ ms' = ms).
  - apply implMD_modify. apply evt_done. auto.
  - intros [] d' s' ms' (E & -> & ->). inversion E; subst. exact H0.
Qed.
 

Lemma set_pc_set_pcSU1 : forall (v : vmc) a b, set_pc (set_pc v a) b = set_pc v b.
Proof. intros [] a b. reflexivity. Qed.
 

Lemma presS_store2_U1 : forall {rc : runConstT} F st (L : list block) m0 m m' (W : Z -> Prop) l h l2 h2,
  RHEAP st (ac_lb F ++ L) m0 -> suactx_ok F -> ac_sp F - SU_DS_FRAME <= l -> ATOP <= l2 -> h2 <= ac_sp F - SU_DS_FRAME ->
  munch [(l, h); (l2, h2)] m m' -> wmono psegsUS m m' -> (forall a, l <= a < h -> W a) ->
  presSU F W m m'.
Proof.
  intros rc F st L m0 m m' W l h l2 h2 HP AOK SPL L2 H2 MU WM HW a Ha HC.
  pose proof AOK as (A16 & ALO & ALS & AAB & AB47 & INB & PKC). pose proof (@ATOP_lo rc) as AL. unfold ARM_STACK_SU in ALS.
  split; [| intros X; apply WM; exact X].
  apply MU. rewrite wa_unsigned by lia. cbn.
  unfold pclientSU, GLOBALS_TOP in HC. destruct HC as [[H1 H2']|[HC|[HC _]]].
  - split; [intros Hin; exact (H2' (HW a Hin))| split; [intros Hin; unfold SU_DS_FRAME in *; lia| exact I]].
  - destruct HC as (b & Hb & Hr).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact Hb)) as (Q1 & _ & _ & Q4 & _).
    split; [intros Hin; lia| split; [intros Hin; lia| exact I]].
  - split; [intros Hin; lia| split; [intros Hin; lia| exact I]].
Qed.

 
Lemma prstep_stepsU1 : forall (d1 d2 : DS), OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.prstep d1 d2 -> d_steps d2 = d_steps d1.
Proof. intros d1 d2 (p & r & -> & _). destruct d1; reflexivity. Qed.

 

Lemma unsU1 : forall z, 0 <= z < 2^64 -> bv_unsigned (Z_to_bv 64 z) = z.
Proof. intros z H. change (Z_to_bv 64 z) with (wa z). apply wa_unsigned. exact H. Qed.

Lemma sum16384_U1 : forall dl, 0 <= dl <= 16384 -> sum_nat [Z.to_nat dl; Z.to_nat (16384 - dl)] = 16384%nat.
Proof.
  intros dl H. cbn [sum_nat]. rewrite Nat.add_0_r, <- Z2Nat.inj_add by lia.
  replace (dl + (16384 - dl)) with 16384 by lia. reflexivity.
Qed.

Lemma scr_tail4_U1 : forall (LA0 : list block) b4 b3 b2 b1, PA_minv.scr_tail (LA0 ++ [b4; b3; b2; b1]) = [b3; b2; b1].
Proof.
  intros LA0 b4 b3 b2 b1. unfold PA_minv.scr_tail. rewrite length_app. cbn [length].
  replace (length LA0 + 4 - 3)%nat with (length LA0 + 1)%nat by lia.
  rewrite skipn_app. replace (length LA0 + 1 - length LA0)%nat with 1%nat by lia.
  rewrite skipn_all2 by lia. reflexivity.
Qed.

 
Lemma scr_ids_U1 : forall (LB LA0 LBL : list block) (q1 q2 q3 q4 : bptr) (A1 A2 A3 A4 : Z),
  List.NoDup (map blk_id (LB ++ (LA0 ++ [(q4, A4, 32784); (q3, A3, 32784); (q2, A2, 16400); (q1, A1, 8208)]) ++ LBL)) -> q2 <> q1.
Proof.
  intros LB LA0 LBL q1 q2 q3 q4 A1 A2 A3 A4 ND E. subst q2.
  rewrite !map_app in ND. apply NoDup_app_remove_l in ND. apply NoDup_app_remove_r in ND. apply NoDup_app_remove_l in ND.
  cbn in ND. inversion ND as [|x l N1 ND1]; subst. inversion ND1 as [|y l2 N2 ND2]; subst. inversion ND2 as [|z l3 N3 ND3]; subst.
  apply N3. left. reflexivity.
Qed.
Lemma scr_ids32_U1 : forall (LB LA0 LBL : list block) (q1 q2 q3 q4 : bptr) (A1 A2 A3 A4 : Z),
  List.NoDup (map blk_id (LB ++ (LA0 ++ [(q4, A4, 32784); (q3, A3, 32784); (q2, A2, 16400); (q1, A1, 8208)]) ++ LBL)) -> q3 <> q2.
Proof.
  intros LB LA0 LBL q1 q2 q3 q4 A1 A2 A3 A4 ND E. subst q3.
  rewrite !map_app in ND. apply NoDup_app_remove_l in ND. apply NoDup_app_remove_r in ND. apply NoDup_app_remove_l in ND.
  cbn in ND. inversion ND as [|x l N1 ND1]; subst. inversion ND1 as [|y l2 N2 ND2]; subst.
  apply N2. left. reflexivity.
Qed.

Lemma cs8192_U1 : forall j, Z.of_nat (cells_size [CB 8192 j]) = 8192.
Proof. intros j. reflexivity. Qed.
Lemma cs32768_U1 : forall j, Z.of_nat (cells_size [CB 32768 j]) = 32768.
Proof. intros j. reflexivity. Qed.

 
Lemma page3_U1 : forall n dl, 0 <= n <= dl -> dl <= 16384 ->
  (Z.to_nat n + (Z.to_nat (dl - n) + (Z.to_nat (16384 - dl) + 0)))%nat = 16384%nat.
Proof.
  intros n dl H1 H2. rewrite Nat.add_0_r, <- !Z2Nat.inj_add by lia.
  replace (n + (dl - n + (16384 - dl))) with 16384 by lia. reflexivity.
Qed.

Lemma implMD_ret_bindU1 : forall {A B} (a : A) (k : A -> MD PState bptr DslZlibS.zt DslZlibS.zobj B) (d : DS) st Q ms,
  implM psegsUS (k a d) st Q ms -> implM psegsUS (bindD (ret a) k d) st Q ms.
Proof.
  intros A B a k d st Q ms H0.
  eapply implMD_bind with (Q1 := fun p s' ms' => p = (a, d) /\ s' = st /\ ms' = ms).
  - apply implMD_ret. apply evt_done. auto.
  - intros a' d' s' ms' (E & -> & ->). inversion E; subst. exact H0.
Qed.

 
Definition rest1 (inb : list Z) (dlen : Z) : MD PState bptr DslZlibS.zt DslZlibS.zobj Z :=
  lv <- DslPrimD.dsl_choice 11 ;;
  f2 <- DslPrimD.dsl_flag ;;
  '(rc0, out, dlen') <- OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.zliftZC raw_malloc raw_free ZHooksD.req_zc ZHooksD.G0
                          (fun hk => if f2 then Deflate.compress2_m hk dlen inb (-1 + Z.of_N lv) else Deflate.compress_m hk dlen inb) ;;
  znote ps_so set_so_ps (s"compress lvl=" ++ sdecZ (if f2 then -1 + Z.of_N lv else Z_DEFAULT_COMPRESSION) ++ s" in=" ++ udecZ (zlength inb) ++ nl) ;;;
  (if ((rc0 =? Z_OK) && (dlen' <=? Z.of_N SC_OUT))%bool then
     zreport ps_so set_so_ps (s"  out") rc0 out ;;; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.keepD raw_malloc raw_free K_ZBUF out
   else znote ps_so set_so_ps (s"  rc=" ++ sdecZ rc0 ++ s" dlen=" ++ udecZ dlen' ++ nl)) ;;;
  ret (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.rc_okZ rc0).

 
Definition tail1 (inb : list Z) (lv rc0 : Z) (out : list Z) (dlen' : Z) : MD PState bptr DslZlibS.zt DslZlibS.zobj Z :=
  znote ps_so set_so_ps (s"compress lvl=" ++ sdecZ lv ++ s" in=" ++ udecZ (zlength inb) ++ nl) ;;;
  (if ((rc0 =? Z_OK) && (dlen' <=? Z.of_N SC_OUT))%bool then
     zreport ps_so set_so_ps (s"  out") rc0 out ;;; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.keepD raw_malloc raw_free K_ZBUF out
   else znote ps_so set_so_ps (s"  rc=" ++ sdecZ rc0 ++ s" dlen=" ++ udecZ dlen' ++ nl)) ;;;
  ret (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.rc_okZ rc0).

Lemma implMD_bind_assocU1 : forall {A B C} (m0 : MD PState bptr DslZlibS.zt DslZlibS.zobj A)
    (g : A -> MD PState bptr DslZlibS.zt DslZlibS.zobj B) (f : B -> MD PState bptr DslZlibS.zt DslZlibS.zobj C) (d : DS) st Q ms,
  implM psegsUS (bindD m0 (fun a => bindD (g a) f) d) st Q ms -> implM psegsUS (bindD (bindD m0 g) f d) st Q ms.
Proof. intros A B C m0 g f d st Q ms H. unfold bindD in *. apply MonadX.implM_bind_assoc. exact H. Qed.

Lemma rw_cells_nilU1 : forall m A, 0 <= A <= 2^64 -> rw_cells psegsUS m A [].
Proof.
  intros m A HA. split.
  - split; [exact I| apply bytes_at_nil; lia].
  - split; [lia| split; [cbn; lia| intros i Hi; cbn in Hi; lia]].
Qed.

 
Definition lvl_lineU1 (lv n : Z) : list Z := s"compress lvl=" ++ sdecZ lv ++ s" in=" ++ udecZ n ++ nl.
Lemma lvl_lineU1_len : forall lv n, 1 <= zlength (lvl_lineU1 lv n) <= 239.
Proof.
  intros lv n. unfold lvl_lineU1, zlength, nl. cbv delta [DslBytes.byte].
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.sdecZ_length lv) as L1.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.udecZ_length n) as L2. cbv delta [DslBytes.byte] in L1, L2.
  generalize dependent (sdecZ lv). generalize dependent (udecZ n). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma lvl_lineU1_bytes : forall lv n, Forall (fun ch => 0 <= ch < 256) (lvl_lineU1 lv n).
Proof.
  intros lv n. unfold lvl_lineU1, nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.
Definition rc_lineU1 (r dl : Z) : list Z := s"  rc=" ++ sdecZ r ++ s" dlen=" ++ udecZ dl ++ nl.
Lemma rc_lineU1_len : forall r dl, 1 <= zlength (rc_lineU1 r dl) <= 239.
Proof.
  intros r dl. unfold rc_lineU1, zlength, nl. cbv delta [DslBytes.byte].
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.sdecZ_length r) as L1.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.udecZ_length dl) as L2. cbv delta [DslBytes.byte] in L1, L2.
  generalize dependent (sdecZ r). generalize dependent (udecZ dl). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma rc_lineU1_bytes : forall r dl, Forall (fun ch => 0 <= ch < 256) (rc_lineU1 r dl).
Proof.
  intros r dl. unfold rc_lineU1, nl.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.

 
Local Ltac liU1 H := split; [clear - H; lia| rewrite Z_to_bv_unsigned; try unfold bv_wrap; change (bv_modulus 64) with (2^64); apply mod64_mod32SU1].
Local Ltac luU1 H := split; [clear - H; lia| apply unsigned_lit; clear - H; lia].

Section Arm1SU.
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
  Variable GZCLOSE_STACK_SU : Z.
  #[local] Abbreviation KD := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_def raw_malloc raw_free).
  #[local] Abbreviation KI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_inf raw_malloc raw_free).
  #[local] Abbreviation KG := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_gz raw_malloc raw_free).

   
  Hypothesis LR_FRAME : LR_FRAME_lawSU librep.
  Hypothesis LR_FRAME_S : LR_FRAME_S_lawSU librep.
  Hypothesis LR_VM : LR_VM_lawSU librep.
   
  Hypothesis LR_TSYS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LawTsysSU.LR_TSYS_lawSU librep.
   
  Hypothesis Z1S : zstepS 1%N = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_compress raw_malloc raw_free ps_so set_so_ps.
  Hypothesis BK1S : BudLift.bud_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 1%N.
  Hypothesis BKK1S : BlkLift.blk_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 1%N.
   
  Hypothesis KILL : KILL_SU_stmt KD KI KG librep hp GZCLOSE_STACK_SU.
  Hypothesis HPUT : hput_siteSU_stmt KD KI KG gz_defrep gz_infrep gz_rhinv gz_whinv librep hp GZCLOSE_STACK_SU.
  Hypothesis GZS_LE : 0 <= GZCLOSE_STACK_SU <= GzCloseS.GZCLOSE_STACK_S.
  Hypothesis TW : towrite_stmt.
   
  Hypothesis STAGE : stage_sitePSU_stmt librep hp.
  Hypothesis CBOUND : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.compressBound_seg_r2.compressBound_seg_r2_stmt.
  Hypothesis FLAG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsl_flag_spec_r2.dsl_flag_spec_stmt_r2.
  Hypothesis ZC : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZcStmtDUE.zc_libDUE.
  Hypothesis NOTE : note_siteGSU_stmt.
  Hypothesis REP : report_siteGPSU_stmt.
  Hypothesis KEEP : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.keep_siteOSU.keep_siteOSU_stmt
                      gz_defrep gz_infrep gz_rhinv gz_whinv librep hp GZCLOSE_STACK_SU.

   
  Hypothesis KEEPFILE : forall (kind : Z) (bs : list Z) (pv : Z), (kind = K_RAW \/ kind = K_ZBUF) -> 0 < pv < 2^64 ->
    hput_siteSU.pend_lawsSU KD KI KG gz_defrep gz_infrep gz_rhinv gz_whinv librep hp GZCLOSE_STACK_SU (keep_capSU.keep_viewSU librep bs pv)
      kind (DslZlibS.obj_of_kind kind bs) pv (Z.of_N (lengthN bs)).

   
  Lemma SU_A01_of_core :
    arm_stmtSUx zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 1%N ->
    SU_A01.SU_A01_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof using BK1S BKK1S.
    intros CORE. unfold SU_A01.SU_A01_stmt.
    eapply arm_stmtSUxB_of0; [exact CORE| exact BK1S| exact BKK1S].
  Qed.

  

  Lemma compress1U_tail :
    forall (F : actxSU) (d : DS) (sv : list word) (m : mem) (inb : list Z) (A2 lv rc0 kX : Z) (out : list Z)
           (dX : DS) (stX : PState) (mX : mem) (cX : vmc) (lo1 hi1 : list byte) (FR : bvmap 5 word) (fc : bv 32)
           (x5 x6 x7 x14 x15 x16 x17 x19 s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31 : word),
      suactx_ok F -> length sv = 13%nat -> d_out_bytes d + ARM_OUT_MAX < 2^62 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.keep_siteOSU.KEEP_DEPTH_SU GZCLOSE_STACK_SU <= ARM_STACK_SU -> frm0 fc ->
      MemInvSUc librep hp F dX stX mX cX -> dinv dX -> mf kX d dX -> 0 <= kX <= 40 -> presSU F (winArmSU F) m mX ->
      rw_cells psegsUS mX (ac_sp F - SU_DS_FRAME) [CB 128 lo1] ->
      rw_cells psegsUS mX (ac_sp F - SU_DS_FRAME + 128) [C8 (Z_to_bv 64 (zlength out))] ->
      rw_cells psegsUS mX (ac_sp F - SU_DS_FRAME + 136) [CB 112 hi1] ->
      rw_cells psegsUS mX (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) (map C8 sv) ->
      rw_cells psegsUS mX (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))] -> 0 <= A2 + 16 < 2^64 ->
      bytes_at psegsUS mX (A2 + 16) (to_bytes out) -> Forall (fun b => 0 <= b < 256) out -> zlength out <= 16384 ->
      -2^31 <= rc0 < 2^31 -> -2^31 <= lv < 2^31 -> 0 <= zlength inb < 2^64 ->
      d_alloc_n d + ARM_TICKS_MAX < 2^31 -> GzLocaleP.LOCALE_OK psegsUS m (Z_to_bv 64 RATP) ->
      evt psegsUS (fun ms' => implM psegsUS (tail1 inb lv rc0 out (zlength out) dX) stX
                                  (arm_postSU librep hp F 1 d m sv (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) ms')
        (MS (mkR (Z_to_bv 64 SU1_RET_NOTEA) (Z_to_bv 64 (ac_sp F - SU_DS_FRAME)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) x5 x6 x7
                 (Z_to_bv 64 (ac_sp F + SU_V_OFF)) (Z_to_bv 64 (zlength inb)) (Z_to_bv 64 (ac_sp F + SU_V_OFF)) (Z_to_bv 64 SU1_FMT1)
                 (Z_to_bv 64 lv) (Z_to_bv 64 (zlength inb)) x14 x15 x16 x17 (Z_to_bv 64 rc0) x19 (Z_to_bv 64 SU1_SB)
                 s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31)
            FR (Z_to_bv 64 SU1_NOTE) fc None mX (seg_rom psegsUS)).
  Proof using HPUT KEEP KEEPFILE KILL LR_FRAME LR_VM NOTE REP TW.
    intros F d sv m inb A2 lv rc0 kX out dX stX mX cX lo1 hi1 FR fc x5 x6 x7 x14 x15 x16 x17 x19 s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31
           AOK LSV RM3 KDD FC MCX DIX MFX KXR PRX LOX DLX HBX SVX SOX RA2 OUTX OUTB OUTL RCR LVR INR RM2 LOC0.
    pose proof AOK as (A16 & ALO & ALS & AAB & AB47 & INB & PKC).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    set (SPD := ac_sp F - SU_DS_FRAME) in *.
    assert (ESPD : SPD + SU_DS_FRAME = ac_sp F) by (subst SPD; lia).
    assert (VND : (SU_VNOTE_DEPTH <=? 20592) = true) by (vm_compute; reflexivity). apply Z.leb_le in VND.
    assert (IMGH : AddrUS.img_hi <= 140735332483072) by (apply Z.leb_le; vm_compute; reflexivity).
    assert (SPB : 0 <= SPD <= 2^64) by (unfold SPD, SU_DS_FRAME, ARM_STACK_SU, SU_TR_FRAME in *; clear - ALO ALS AL AAB AB47; lia).
    assert (NV : forall a, ac_sp F - SU_DS_FRAME <= a < ac_sp F -> ~ winVSU F a).
    { intros a Ha X. unfold winVSU, SU_V_OFF in X. lia. }
    assert (CSV : Z.of_nat (cells_size (map C8 sv)) = 104) by (rewrite cs_mapC8_U1, LSV; reflexivity).
    pose proof (zlength_nonneg out) as OUT0.
     
    pose proof MCX as (LAX & LBLX & VX & RELX & WFX & CHX & SCRX & HPX & C6BX & LRX & AEFX & SOFX & PAYX & CFGX & IB1X & IB2X & IB3X
                       & ERRX & UPX & URX & SYSX & SBX & MEMIX & STX & AUXX & GZBX).
    pose proof SCRX as (_ & _ & _ & _ & LA0 & p1 & p2 & p3 & p4 & B1 & B2 & B3 & B4 & j1 & j2 & j3 & ELA & SCC & _ & _ & _).
    pose proof (proj1 (rw_cells_app psegsUS _ _ [_] _) SCC) as [_ SCC2]. cbn [cells_size csize Nat.add] in SCC2.
    pose proof (proj1 (rw_cells_app psegsUS _ _ [_] _) SCC2) as [SOUT' _].
    replace (PDSL_STATICS + 8 + Z.of_nat 8) with (PDSL_STATICS + 16) in SOUT' by lia.
    assert (IN2 : In (p2, B2, 16400) (ac_lb F ++ LAX ++ LBLX)).
    { apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; clear; cbn; tauto. }
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HPX IN2) as (Z1 & Z2 & Z3 & Z4 & Z5). cbn in Z1, Z2, Z3, Z4, Z5.
    assert (EB2 : B2 = A2).
    { pose proof (rw_cells_C8_lit_eqSU1 _ _ _ _ SOX SOUT' RA2 ltac:(clear - Z1 Z4 AH; lia)) as E. clear - E. lia. }
    subst B2.
    clear VX RELX WFX CHX SCRX HPX C6BX LRX AEFX SOFX PAYX CFGX IB1X IB2X IB3X ERRX UPX URX SYSX SBX STX AUXX GZBX SCC SCC2 SOUT' IN2 ELA.
    assert (OBX : d_out_bytes dX + 239 * 3 < 2^63).
    { pose proof (mf_out_bytes _ _ _ MFX) as O. unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3. clear - O RM3 KXR. lia. }
    assert (PCX : d_pc dX <= d_fe dX) by exact (DinvKeepD.dinv_pc dX DIX).
     
    apply evt_done. unfold tail1.
    eapply implMD_bind.
    { eapply (NOTE librep hp LR_FRAME LR_VM TW F SPD dX stX mX cX ZF_compress_lvl _ [PA_i lv; PA_lu (zlength inb)] SU1_FMT1 [] []);
        [ exact AOK | exact MCX
        | apply rw_cells_nilU1; exact SPB
        | cbn [cells_size]; unfold SU_DS_FRAME in *; clear - ESPD; lia
        | unfold SPD, SU_DS_FRAME; clear - A16; lia
        | apply Z.le_refl
        | unfold ARM_STACK_SU in *; clear - ALS VND; lia
        | cbn [u64s map app]; apply bytes_at_nil; exact SPB
        | vm_compute; reflexivity
        | cbn [Pf_iface.args_static Pf_iface.arg_static app]; split; [liU1 LVR|]; split; [luU1 INR| exact I]
        | unfold nl; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Common.PrintfL.Printf_zlines12.zline_compress; [exact LVR| exact INR]
        | vm_compute; reflexivity
        | exact (lvl_lineU1_len lv (zlength inb))
        | exact (lvl_lineU1_bytes lv (zlength inb))
        | unfold zlength; cbn [length Z.of_nat]; unfold SU_V_OFF, SU_DS_FRAME in *; clear - ESPD; lia
        | clear - OBX; lia
        | exact FC ]. }
    cbv beta. intros [] d1 st1 ms1 PO1.
    destruct PO1 as (o0 & o1 & o2 & k0 & k1 & k2 & k3 & k4 & k5 & k6 & k7 & o3 & o4 & o5 & o6 & FR1 & fc1 & m1 & -> & FC1 & Ed1 & MC1
                     & FRc1 & PR1 & MU1 & WM1).
    cbn [snd] in Ed1. subst d1.
    rewrite (ret_pc_even SU1_RET_NOTEA) by (unfold SU1_RET_NOTEA; cbn; lia).
    unfold wz in *.
    fold (lvl_lineU1 lv (zlength inb)) in MC1 |- *.
    set (l1 := lvl_lineU1 lv (zlength inb)) in *.
    assert (LL1 : 1 <= zlength l1 <= 239) by exact (lvl_lineU1_len lv (zlength inb)).
    assert (MF1 : mf 1 dX (PA_model.vnote_d true l1 dX)) by (apply PA_model.vnote_d_mf; [clear - LL1; lia| exact PCX]).
    assert (DI1 : dinv (PA_model.vnote_d true l1 dX)) by (apply PA_model.vnote_d_dinv; [clear - LL1; lia| clear - OBX; lia| exact DIX]).
    set (d1 := PA_model.vnote_d true l1 dX) in *.
    assert (PC1 : d_pc d1 <= d_fe d1) by (pose proof (mf_pc _ _ _ MF1); pose proof (mf_fe _ _ _ MF1); lia).
    assert (OB1 : d_out_bytes d1 + 239 * 2 < 2^63) by (pose proof (mf_out_bytes _ _ _ MF1); clear - OBX H; lia).
     
    assert (LO1 : rw_cells psegsUS m1 SPD [CB 128 lo1]).
    { eapply (PA_hnO.rw_cells_presSU_keepO F (winVSU F) mX m1); [exact LOX| exact PR1| subst SPD; lia| cbn; unfold SU_DS_FRAME, SU_TR_FRAME in *; lia|].
      intros a Ha. apply NV. cbn in Ha. subst SPD. unfold SU_DS_FRAME in *. lia. }
    assert (DL1 : rw_cells psegsUS m1 (SPD + 128) [C8 (Z_to_bv 64 (zlength out))]).
    { eapply (PA_hnO.rw_cells_presSU_keepO F (winVSU F) mX m1); [exact DLX| exact PR1| subst SPD; lia| cbn; unfold SU_DS_FRAME, SU_TR_FRAME in *; lia|].
      intros a Ha. apply NV. cbn in Ha. subst SPD. unfold SU_DS_FRAME in *. lia. }
    assert (HB1 : rw_cells psegsUS m1 (SPD + 136) [CB 112 hi1]).
    { eapply (PA_hnO.rw_cells_presSU_keepO F (winVSU F) mX m1); [exact HBX| exact PR1| subst SPD; lia| cbn; unfold SU_DS_FRAME, SU_TR_FRAME in *; lia|].
      intros a Ha. apply NV. cbn in Ha. subst SPD. unfold SU_DS_FRAME in *. lia. }
    assert (SV1 : rw_cells psegsUS m1 (SPD + SU_DS_SAVES_OFF) (map C8 sv)).
    { eapply (PA_hnO.rw_cells_presSU_keepO F (winVSU F) mX m1); [exact SVX| exact PR1| unfold SU_DS_SAVES_OFF; subst SPD; lia| rewrite CSV; unfold SU_DS_SAVES_OFF, SU_DS_FRAME, SU_TR_FRAME in *; lia|].
      intros a Ha. apply NV. rewrite CSV in Ha. unfold SU_DS_SAVES_OFF in Ha. subst SPD. unfold SU_DS_FRAME in *. lia. }
    assert (SO1 : rw_cells psegsUS m1 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]).
    { eapply rw_cells_transport; [exact SOX| exact MU1| exact WM1|].
      unfold note_siteGSU.noteW_GSU, PDSL_STATICS. cbn. unfold SU_V_OFF, ARM_STACK_SU, SU_DS_FRAME in *. clear - ALO ALS AL ESPD IMGH. lia. }
    assert (OUT1 : bytes_at psegsUS m1 (A2 + 16) (to_bytes out)).
    { eapply bytes_at_transport; [exact OUTX| exact MU1|]. unfold note_siteGSU.noteW_GSU. rewrite PA_fr_lib.to_bytes_length.
      cbn [disjoint_from fst snd]. unfold zlength in OUTL. unfold SU_V_OFF, ARM_STACK_SU, SU_DS_FRAME in *.
      clear - Z1 Z2 Z3 Z4 Z5 ALO ALS AL ESPD OUTL. lia. }
    pose proof MC1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI1 & _ & _ & _).
    assert (PRX1 : presSU F (winArmSU F) m m1).
    { eapply PA_fr_lib.presSU_trans; [exact PRX|]. eapply PA_hnO.presSU_weakenO; [| exact PR1]. intros a Ha. left. exact Ha. }
     
    apply PA_fr_lib.implM_prefix'.
    eapply (su1_s9 _ SPD rc0 (zlength out) (A2 + 16) m1 FR1 fc1).
    { unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *. clear - ALO ALS AL IMGH. lia. }
    { unfold SPD, SU_DS_FRAME, SU_TR_FRAME in *. clear - AAB AB47. lia. }
    { unfold SPD, SU_DS_FRAME in *. clear - A16. lia. }
    { exact MEMI1. }
    { exact RCR. }
    { clear - OUT0 OUTL. lia. }
    { exact RA2. }
    { exact DL1. }
    { rewrite <- su1_page_out. unfold SU1_SB. exact SO1. }
    -  
      intros RNZ.
      apply evt_done.
      destruct ((rc0 =? Z_OK) && (zlength out <=? Z.of_N SC_OUT))%bool eqn:CND.
      { exfalso. apply andb_prop in CND. destruct CND as [CN1 _]. apply Z.eqb_eq in CN1. exact (RNZ CN1). }
      apply PA_fr_lib.implM_prefix'.
      apply su1_s12.
      apply evt_done.
      eapply implMD_bind.
      { eapply (NOTE librep hp LR_FRAME LR_VM TW F SPD d1 st1 m1 _ ZF_rc _ [PA_i rc0; PA_lu (zlength out)] SU1_FMT2 [] []);
          [ exact AOK | exact MC1
          | apply rw_cells_nilU1; exact SPB
          | cbn [cells_size]; unfold SU_DS_FRAME in *; clear - ESPD; lia
          | unfold SPD, SU_DS_FRAME; clear - A16; lia
          | apply Z.le_refl
          | unfold ARM_STACK_SU in *; clear - ALS VND; lia
          | cbn [u64s map app]; apply bytes_at_nil; exact SPB
          | vm_compute; reflexivity
          | cbn [Pf_iface.args_static Pf_iface.arg_static app]; split; [liU1 RCR|];
            assert (OUR : 0 <= zlength out < 2^64) by (clear - OUT0 OUTL; lia); split; [luU1 OUR| exact I]
          | unfold nl; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Common.PrintfL.Printf_zlines12.zline_rc_dlen; [exact RCR| clear - OUT0 OUTL; lia]
          | vm_compute; reflexivity
          | exact (rc_lineU1_len rc0 (zlength out))
          | exact (rc_lineU1_bytes rc0 (zlength out))
          | unfold zlength; cbn [length Z.of_nat]; unfold SU_V_OFF, SU_DS_FRAME in *; clear - ESPD; lia
          | clear - OB1; lia
          | exact FC1 ]. }
      cbv beta. intros [] d2 st2 ms2 PO2.
      destruct PO2 as (q0 & q1 & q2 & r0 & r1 & r2 & r3 & r4 & r5 & r6 & r7 & q3 & q4 & q5 & q6 & FR2 & fc2 & m2 & -> & FC2 & Ed2 & MC2
                       & FRc2 & PR2 & MU2 & WM2).
      cbn [snd] in Ed2. subst d2.
      rewrite (ret_pc_even SU1_EXIT) by (unfold SU1_EXIT; cbn; lia).
      unfold wz in *.
      fold (rc_lineU1 rc0 (zlength out)) in MC2 |- *.
      set (l2 := rc_lineU1 rc0 (zlength out)) in *.
      assert (LL2 : 1 <= zlength l2 <= 239) by exact (rc_lineU1_len rc0 (zlength out)).
      assert (MF2 : mf 1 d1 (PA_model.vnote_d true l2 d1)) by (apply PA_model.vnote_d_mf; [clear - LL2; lia| exact PC1]).
      set (d2 := PA_model.vnote_d true l2 d1) in *.
      apply implMD_ret.
      eapply (su1_s13 _ rc0 m2 FR2 fc2); [exact RCR|].
      apply evt_done.
       
      assert (LO2 : rw_cells psegsUS m2 SPD [CB 128 lo1]).
      { eapply (PA_hnO.rw_cells_presSU_keepO F (winVSU F) m1 m2); [exact LO1| exact PR2| subst SPD; lia| cbn; unfold SU_DS_FRAME, SU_TR_FRAME in *; lia|].
        intros a Ha. apply NV. cbn in Ha. subst SPD. unfold SU_DS_FRAME in *. lia. }
      assert (DL2 : rw_cells psegsUS m2 (SPD + 128) [C8 (Z_to_bv 64 (zlength out))]).
      { eapply (PA_hnO.rw_cells_presSU_keepO F (winVSU F) m1 m2); [exact DL1| exact PR2| subst SPD; lia| cbn; unfold SU_DS_FRAME, SU_TR_FRAME in *; lia|].
        intros a Ha. apply NV. cbn in Ha. subst SPD. unfold SU_DS_FRAME in *. lia. }
      assert (HB2 : rw_cells psegsUS m2 (SPD + 136) [CB 112 hi1]).
      { eapply (PA_hnO.rw_cells_presSU_keepO F (winVSU F) m1 m2); [exact HB1| exact PR2| subst SPD; lia| cbn; unfold SU_DS_FRAME, SU_TR_FRAME in *; lia|].
        intros a Ha. apply NV. cbn in Ha. subst SPD. unfold SU_DS_FRAME in *. lia. }
      assert (SV2 : rw_cells psegsUS m2 (SPD + SU_DS_SAVES_OFF) (map C8 sv)).
      { eapply (PA_hnO.rw_cells_presSU_keepO F (winVSU F) m1 m2); [exact SV1| exact PR2| unfold SU_DS_SAVES_OFF; subst SPD; lia| rewrite CSV; unfold SU_DS_SAVES_OFF, SU_DS_FRAME, SU_TR_FRAME in *; lia|].
        intros a Ha. apply NV. rewrite CSV in Ha. unfold SU_DS_SAVES_OFF in Ha. subst SPD. unfold SU_DS_FRAME in *. lia. }
      assert (LB2 : rw_cells psegsUS m2 SPD ([] ++ [CB 128 lo1; C8 (Z_to_bv 64 (zlength out)); CB 112 hi1] ++ [])).
      { cbn [app]. apply (proj2 (rw_cells_app psegsUS _ _ [_] _)). split; [exact LO2|]. cbn [cells_size csize].
        change (Z.of_nat 128) with 128. apply (proj2 (rw_cells_app psegsUS _ _ [_] _)). split; [exact DL2|]. cbn [cells_size csize].
        change (Z.of_nat 8) with 8. replace (SPD + 128 + 8) with (SPD + 136) by lia. exact HB2. }
      pose proof (rw_cells_merge psegsUS m2 _ [] _ [] LB2) as LB2'. cbn [app cells_size csize Nat.add] in LB2'.
      assert (PR02 : presSU F (winArmSU F) m m2).
      { eapply PA_fr_lib.presSU_trans; [exact PRX1|]. eapply PA_hnO.presSU_weakenO; [| exact PR2]. intros a Ha. left. exact Ha. }
      assert (MF02 : mf (kX + 1 + 1) d d2).
      { eapply mf_trans; [eapply mf_trans; [exact MFX| exact MF1| lia| lia]| exact MF2| lia| lia]. }
      assert (AF2 : arm_frame d d2) by (eapply mf_arm_frame; [exact MF02| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
      unfold arm_postSU. cbv beta iota.
      exists (Z_to_bv 64 SU1_EXIT), q0, q1, q2, (Z_to_bv 64 (ac_sp F + SU_V_OFF)), r0, r1, r2, r3, r4, r5, r6, r7,
        (Z_to_bv 64 rc0), x19, (Z_to_bv 64 SU1_SB), s5, s6, s7, s8, s9, s10, s11, q3, q4, q5, q6, FR2, fc2, m2.
      eexists.
      split; [unfold wz, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.rc_okZ, Z_OK, DSL_OK, DSL_LIBERR; reflexivity|].
      split; [exact FC2|].
      split; [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.rc_okZ, Z_OK, DSL_OK, DSL_LIBERR; destruct (rc0 =? 0); lia|].
      split; [eexists; exact MC2|].
      split; [exact SV2|].
      split; [exact LB2'|].
      split; [exact PR02|].
      exact AF2.
    -  
      intros _ DG. exfalso. clear - DG OUTL. lia.
    -  
      intros R0 DLE. subst rc0.
      apply evt_done.
      destruct ((0 =? Z_OK) && (zlength out <=? Z.of_N SC_OUT))%bool eqn:CND.
      2:{ exfalso. unfold Z_OK in CND. rewrite Z.eqb_refl in CND. cbn [andb] in CND. apply Z.leb_gt in CND.
          change (Z.of_N SC_OUT) with 16384 in CND. clear - CND DLE. lia. }
      apply implMD_bind_assocU1.
      eapply implMD_bind.
      { eapply (REP librep hp LR_FRAME LR_VM TW F SPD d1 st1 m1 _ (s"  out") out SU1_RFMT (A2 + 16) 0 []);
          [ exact AOK | exact MC1
          | apply rw_cells_nilU1; exact SPB
          | cbn [cells_size]; unfold SU_DS_FRAME in *; clear - ESPD; lia
          | unfold SPD, SU_DS_FRAME; clear - A16; lia
          | apply Z.le_refl
          | unfold ARM_STACK_SU in *; clear - ALS VND; lia
          | vm_compute; reflexivity
          | cbn; lia
          | lia
          | exact OUTB
          | unfold u8ro, F_fmt_fp_lib.zb; exact OUT1
          | clear - Z1 Z2 Z3 Z4 Z5; lia
          | unfold zlength in *; clear - Z1 Z2 Z3 Z4 Z5 AH OUTL; lia
          | clear - OB1; lia
          | exact FC1 ]. }
      cbv beta. intros [] d2 st2 ms2 PO2.
      destruct PO2 as (q0 & q1 & q2 & r0 & r1 & r2 & r3 & r4 & r5 & r6 & r7 & q3 & q4 & q5 & q6 & FR2 & fc2 & m2 & -> & FC2 & Ed2 & MC2
                       & FRc2 & PR2 & MU2 & WM2).
      cbn [snd] in Ed2. subst d2.
      rewrite (ret_pc_even SU1_RET_REPORT) by (unfold SU1_RET_REPORT; cbn; lia).
      unfold wz in *.
      set (l2 := firstn 239 (report_line (s"  out") 0 out)) in *.
      assert (LL2 : zlength l2 <= 239) by (subst l2; unfold zlength; rewrite length_firstn; clear; lia).
      assert (MF2 : mf 1 d1 (PA_model.vnote_d true l2 d1)) by (apply PA_model.vnote_d_mf; [exact LL2| exact PC1]).
      assert (DI2 : dinv (PA_model.vnote_d true l2 d1)) by (apply PA_model.vnote_d_dinv; [exact LL2| clear - OB1; lia| exact DI1]).
      set (d2 := PA_model.vnote_d true l2 d1) in *.
      assert (PC2 : d_pc d2 <= d_fe d2) by (pose proof (mf_pc _ _ _ MF2); pose proof (mf_fe _ _ _ MF2); lia).
      assert (LO2 : rw_cells psegsUS m2 SPD [CB 128 lo1]).
      { eapply (PA_hnO.rw_cells_presSU_keepO F (winVSU F) m1 m2); [exact LO1| exact PR2| subst SPD; lia| cbn; unfold SU_DS_FRAME, SU_TR_FRAME in *; lia|].
        intros a Ha. apply NV. cbn in Ha. subst SPD. unfold SU_DS_FRAME in *. lia. }
      assert (DL2 : rw_cells psegsUS m2 (SPD + 128) [C8 (Z_to_bv 64 (zlength out))]).
      { eapply (PA_hnO.rw_cells_presSU_keepO F (winVSU F) m1 m2); [exact DL1| exact PR2| subst SPD; lia| cbn; unfold SU_DS_FRAME, SU_TR_FRAME in *; lia|].
        intros a Ha. apply NV. cbn in Ha. subst SPD. unfold SU_DS_FRAME in *. lia. }
      assert (HB2 : rw_cells psegsUS m2 (SPD + 136) [CB 112 hi1]).
      { eapply (PA_hnO.rw_cells_presSU_keepO F (winVSU F) m1 m2); [exact HB1| exact PR2| subst SPD; lia| cbn; unfold SU_DS_FRAME, SU_TR_FRAME in *; lia|].
        intros a Ha. apply NV. cbn in Ha. subst SPD. unfold SU_DS_FRAME in *. lia. }
      assert (SV2 : rw_cells psegsUS m2 (SPD + SU_DS_SAVES_OFF) (map C8 sv)).
      { eapply (PA_hnO.rw_cells_presSU_keepO F (winVSU F) m1 m2); [exact SV1| exact PR2| unfold SU_DS_SAVES_OFF; subst SPD; lia| rewrite CSV; unfold SU_DS_SAVES_OFF, SU_DS_FRAME, SU_TR_FRAME in *; lia|].
        intros a Ha. apply NV. rewrite CSV in Ha. unfold SU_DS_SAVES_OFF in Ha. subst SPD. unfold SU_DS_FRAME in *. lia. }
      assert (SO2 : rw_cells psegsUS m2 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]).
      { eapply rw_cells_transport; [exact SO1| exact MU2| exact WM2|].
        unfold note_siteGSU.noteW_GSU, PDSL_STATICS. cbn. unfold SU_V_OFF, ARM_STACK_SU, SU_DS_FRAME in *. clear - ALO ALS AL ESPD IMGH. lia. }
      assert (OUT2 : bytes_at psegsUS m2 (A2 + 16) (to_bytes out)).
      { eapply bytes_at_transport; [exact OUT1| exact MU2|]. unfold note_siteGSU.noteW_GSU. rewrite PA_fr_lib.to_bytes_length.
        cbn [disjoint_from fst snd]. unfold zlength in OUTL. unfold SU_V_OFF, ARM_STACK_SU, SU_DS_FRAME in *.
        clear - Z1 Z2 Z3 Z4 Z5 ALO ALS AL ESPD OUTL. lia. }
      pose proof MC2 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI2 & _ & _ & _).
       
      apply PA_fr_lib.implM_prefix'.
      eapply (su1_s10 _ SPD (zlength out) (A2 + 16) m2 FR2 fc2).
      { unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *. clear - ALO ALS AL IMGH. lia. }
      { unfold SPD, SU_DS_FRAME, SU_TR_FRAME in *. clear - AAB AB47. lia. }
      { unfold SPD, SU_DS_FRAME in *. clear - A16. lia. }
      { exact MEMI2. }
      { clear - OUT0 OUTL. lia. }
      { exact RA2. }
      { exact DL2. }
      { rewrite <- su1_page_out. unfold SU1_SB. exact SO2. }
      apply evt_done.
       
      destruct (proj1 (MemInvSUc_NL librep hp F d2 st2 m2 _) MC2) as (LA2 & LBL2 & NL2 & LR2).
      pose proof NL2 as (_ & _ & _ & _ & SCR2 & HP2 & _).
      pose proof SCR2 as (_ & _ & _ & _ & LA0' & pp1 & pp2 & pp3 & pp4 & A1' & A2' & A3' & A4' & _ & _ & _ & ELA2 & SCC2 & _ & _ & _).
      pose proof (proj1 (rw_cells_app psegsUS _ _ [_] _) SCC2) as [_ SCC2b]. cbn [cells_size csize Nat.add] in SCC2b.
      pose proof (proj1 (rw_cells_app psegsUS _ _ [_] _) SCC2b) as [SO2' _].
      replace (PDSL_STATICS + 8 + Z.of_nat 8) with (PDSL_STATICS + 16) in SO2' by lia.
      assert (IN2L : In (pp2, A2', 16400) (ac_lb F ++ LA2 ++ LBL2)).
      { apply in_or_app; right; apply in_or_app; left; rewrite ELA2; apply in_or_app; right; clear; cbn; tauto. }
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP2 IN2L) as (X1 & X2 & X3 & X4 & X5). cbn in X1, X2, X3, X4, X5.
      assert (EA2 : A2' = A2).
      { pose proof (rw_cells_C8_lit_eqSU1 _ _ _ _ SO2 SO2' RA2 ltac:(clear - X1 X4 AH; lia)) as E. clear - E. lia. }
      subst A2'.
       
      assert (LOC2 : GzLocaleP.LOCALE_OK psegsUS m2 (Z_to_bv 64 RATP)).
      { apply (LocalePresSU.LOCALE_OK_presSU F _ _ _ PR2). apply (LocalePresSU.LOCALE_OK_presSU F _ _ _ PRX1). exact LOC0. }
      assert (TK2 : d_alloc_n d2 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseM.GZCLOSE_TICKS_S < 2^31).
      { assert (MF02 : mf (kX + 1 + 1) d d2).
        { eapply mf_trans; [eapply mf_trans; [exact MFX| exact MF1| lia| lia]| exact MF2| lia| lia]. }
        pose proof (mf_alloc_n _ _ _ MF02) as AN. clear - AN RM2 KXR.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseM.GZCLOSE_TICKS_S, ARM_TICKS_MAX in *. lia. }
      eapply implMD_bind.
      { eapply (KEEP KILL HPUT KEEPFILE LR_FRAME F SPD [] d2 st2 m2 _ LA2 LBL2 K_ZBUF out (A2 + 16) (pp2, A2, 16400));
          [ exact AOK
          | exact NL2 | exact LR2
          | apply rw_cells_nilU1; exact SPB
          | cbn [cells_size]; unfold SU_DS_FRAME in *; clear - ESPD; lia
          | unfold SPD, SU_DS_FRAME; clear - A16; lia
          | apply Z.le_refl
          | unfold ARM_STACK_SU in *; clear - ALS KDD; lia
          | exact DI2 | exact PC2
          | right; reflexivity
          | exact OUTB
          | unfold zlength in *; clear - OUTL; lia
          | exact OUT2 | exact IN2L
          | cbn [blk_addr blk_size fst snd]; lia
          | cbn [blk_addr blk_size fst snd]; unfold zlength in *; clear - OUTL; lia
          | unfold SU1_RET_KEEP; rewrite unsigned_lit by (cbn; lia); cbn; reflexivity
          | exact FC2
          | exact LOC2
          | exact TK2 ]. }
      cbv beta. intros [] d3 st3 ms3 PO3.
      destruct PO3 as (ra3 & v0 & v1 & v2 & e0 & e1 & e2 & e3 & e4 & e5 & e6 & e7 & v3 & v4 & v5 & v6 & FR3 & fc3 & m3 & c3 & -> & FC3
                       & MC3 & FRc3 & PR3 & DI3 & MF3).
      cbn [snd] in MC3, DI3, MF3.
      apply implMD_ret.
      rewrite (ret_pc_even SU1_RET_KEEP) by (unfold SU1_RET_KEEP; cbn; lia).
      unfold wz in *.
      apply su1_s11.
      eapply (su1_s13 _ 0 m3 FR3 fc3); [lia|].
      apply evt_done.
       
      assert (LO3 : rw_cells psegsUS m3 SPD [CB 128 lo1]).
      { eapply (PA_hnO.rw_cells_presSU_keepO F (winVSU F) m2 m3); [exact LO2| exact PR3| subst SPD; lia| cbn; unfold SU_DS_FRAME, SU_TR_FRAME in *; lia|].
        intros a Ha. apply NV. cbn in Ha. subst SPD. unfold SU_DS_FRAME in *. lia. }
      assert (DL3 : rw_cells psegsUS m3 (SPD + 128) [C8 (Z_to_bv 64 (zlength out))]).
      { eapply (PA_hnO.rw_cells_presSU_keepO F (winVSU F) m2 m3); [exact DL2| exact PR3| subst SPD; lia| cbn; unfold SU_DS_FRAME, SU_TR_FRAME in *; lia|].
        intros a Ha. apply NV. cbn in Ha. subst SPD. unfold SU_DS_FRAME in *. lia. }
      assert (HB3 : rw_cells psegsUS m3 (SPD + 136) [CB 112 hi1]).
      { eapply (PA_hnO.rw_cells_presSU_keepO F (winVSU F) m2 m3); [exact HB2| exact PR3| subst SPD; lia| cbn; unfold SU_DS_FRAME, SU_TR_FRAME in *; lia|].
        intros a Ha. apply NV. cbn in Ha. subst SPD. unfold SU_DS_FRAME in *. lia. }
      assert (SV3 : rw_cells psegsUS m3 (SPD + SU_DS_SAVES_OFF) (map C8 sv)).
      { eapply (PA_hnO.rw_cells_presSU_keepO F (winVSU F) m2 m3); [exact SV2| exact PR3| unfold SU_DS_SAVES_OFF; subst SPD; lia| rewrite CSV; unfold SU_DS_SAVES_OFF, SU_DS_FRAME, SU_TR_FRAME in *; lia|].
        intros a Ha. apply NV. rewrite CSV in Ha. unfold SU_DS_SAVES_OFF in Ha. subst SPD. unfold SU_DS_FRAME in *. lia. }
      assert (LB3 : rw_cells psegsUS m3 SPD ([] ++ [CB 128 lo1; C8 (Z_to_bv 64 (zlength out)); CB 112 hi1] ++ [])).
      { cbn [app]. apply (proj2 (rw_cells_app psegsUS _ _ [_] _)). split; [exact LO3|]. cbn [cells_size csize].
        change (Z.of_nat 128) with 128. apply (proj2 (rw_cells_app psegsUS _ _ [_] _)). split; [exact DL3|]. cbn [cells_size csize].
        change (Z.of_nat 8) with 8. replace (SPD + 128 + 8) with (SPD + 136) by lia. exact HB3. }
      pose proof (rw_cells_merge psegsUS m3 _ [] _ [] LB3) as LB3'. cbn [app cells_size csize Nat.add] in LB3'.
      assert (PR03 : presSU F (winArmSU F) m m3).
      { eapply PA_fr_lib.presSU_trans; [exact PRX1|]. eapply PA_fr_lib.presSU_trans.
        - eapply PA_hnO.presSU_weakenO; [| exact PR2]. intros a Ha. left. exact Ha.
        - eapply PA_hnO.presSU_weakenO; [| exact PR3]. intros a Ha. left. exact Ha. }
      assert (MF03 : mf (kX + 1 + 1 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseM.GZCLOSE_TICKS_S) d d3).
      { eapply mf_trans; [eapply mf_trans; [eapply mf_trans; [exact MFX| exact MF1| lia| lia]| exact MF2| lia| lia]| exact MF3| lia|].
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseM.GZCLOSE_TICKS_S; lia. }
      assert (AF3 : arm_frame d d3).
      { eapply mf_arm_frame; [exact MF03|]. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseM.GZCLOSE_TICKS_S, ARM_OUT_MAX, ARM_NOTES_MAX. lia. }
      unfold arm_postSU. cbv beta iota.
      exists ra3, v0, v1, v2, (Z_to_bv 64 (ac_sp F + SU_V_OFF)), e0, e1, e2, e3, e4, e5, e6, e7,
        (Z_to_bv 64 0), x19, (Z_to_bv 64 SU1_SB), s5, s6, s7, s8, s9, s10, s11, v3, v4, v5, v6, FR3, fc3, m3.
      eexists.
      split; [unfold wz, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.rc_okZ, Z_OK, DSL_OK, DSL_LIBERR; reflexivity|].
      split; [exact FC3|].
      split; [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.rc_okZ, Z_OK, DSL_OK, DSL_LIBERR; cbn; lia|].
      split; [eexists; exact MC3|].
      split; [exact SV3|].
      split; [exact LB3'|].
      split; [exact PR03|].
      exact AF3.
  Qed.

  

  Lemma compress1U_close :
    forall (F : actxSU) (d : DS) (st st' : PState) (sv : list word) (m : mem) (A1 A2 dl : Z)
           (d9 d1 : DS) (m9 m' : mem) (c9 : vmc) (LA9 LBL9 : list block) (lo1 hi1 : list byte) (L : list ZHooksD.zev)
           (out : list Z) (junk' : list byte),
      suactx_ok F -> d_alloc_n d + ARM_TICKS_MAX < 2^31 ->
      MemInvSUcNL hp F d9 st m9 c9 LA9 LBL9 (Z_to_bv 64 (zt_errno (d_t d9))) -> librep m9 d9 (pws c9) LA9 LBL9 ->
      dinv d9 -> mf 0 d d9 -> presSU F (winArmSU F) m m9 ->
      rw_cells psegsUS m9 (ac_sp F - SU_DS_FRAME) [CB 128 lo1] ->
      rw_cells psegsUS m9 (ac_sp F - SU_DS_FRAME + 136) [CB 112 hi1] ->
      rw_cells psegsUS m9 (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) (map C8 sv) -> length sv = 13%nat ->
      rw_cells psegsUS m9 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16))] ->
      rw_cells psegsUS m9 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))] ->
      0 <= A1 + 16 < 2^64 -> 0 <= A2 + 16 < 2^64 -> 0 <= dl <= 16384 ->
       
      Malloc.c_brk (Malloc.s_ctx (ps_m st')) <> Malloc.BrkUntried ->
      RHEAP st' (ac_lb F ++ LA9 ++ LBL9) m' -> ps_so st' = ps_so st ->
      d1 = sd_alloc_n d9 (d_alloc_n d1) -> d_alloc_n d9 <= d_alloc_n d1 <= d_alloc_n d9 + ZcStmtDU.ZC_TICKS ->
      aef_cells psegsUS PAEF_BLOCK PAEF_EXT m' d1 -> mem_inv psegsUS m' -> stk psegsUS m' (ac_lo F) (ac_sp F - SU_DS_FRAME) ->
      rw_cells psegsUS m' RERRNO
        [C4 (if OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.has_deny L then Z_to_bv 64 12 else Z_to_bv 64 (zt_errno (d_t d9)))] ->
      rauxv_ok m' (ac_ab F) ->
      zlength out <= dl -> Forall (fun b => 0 <= b < 256) out ->
      rw_cells psegsUS m' (A2 + 16) [CB (length out) (to_bytes out); CB (Z.to_nat (dl - zlength out)) junk'] ->
      rw_cells psegsUS m' (ac_sp F - SU_DS_FRAME + 128) [C8 (Z_to_bv 64 (zlength out))] ->
      USpPres.rpres (ac_lb F ++ LA9 ++ LBL9) (ac_sp F - SU_DS_FRAME) (ZcStmtDU.zcX (A2 + 16) dl (ac_sp F - SU_DS_FRAME + 128) 0) m9 m' ->
      MemInvSUc librep hp F (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksSFacts.zc_errno_fix L d1) st' m' c9
      /\ dinv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksSFacts.zc_errno_fix L d1)
      /\ mf ZcStmtDU.ZC_TICKS d (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksSFacts.zc_errno_fix L d1)
      /\ presSU F (winArmSU F) m m'
      /\ rw_cells psegsUS m' (ac_sp F - SU_DS_FRAME) [CB 128 lo1]
      /\ rw_cells psegsUS m' (ac_sp F - SU_DS_FRAME + 136) [CB 112 hi1]
      /\ rw_cells psegsUS m' (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) (map C8 sv)
      /\ rw_cells psegsUS m' (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]
      /\ bytes_at psegsUS m' (A2 + 16) (to_bytes out).
  Proof using LR_FRAME_S LR_TSYS LR_VM.
    intros F d st st' sv m A1 A2 dl d9 d1 m9 m' c9 LA9 LBL9 lo1 hi1 L out junk'
           AOK RM2 NL9 LR9 DI9 MF09 PR9 FLO9 HB9 SV9 LSV SIN9 SOUT9 RA1 RA2 DLR
           BRK' HP' SO' DQ AN AEF' MI' ST' ERR' AUX' OL OB OUT' DLC' RP.
    pose proof AOK as (A16 & ALO & ALS & AAB & AB47 & INB & PKC).
    set (SPD := ac_sp F - SU_DS_FRAME) in *.
    set (LB9 := ac_lb F ++ LA9 ++ LBL9) in *.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (IMGH : AddrUS.img_hi <= 140735332483072) by (apply Z.leb_le; vm_compute; reflexivity).
    assert (STI : PDSL_STATICS + 88 <= AddrUS.img_hi) by (unfold PDSL_STATICS; apply Z.leb_le; vm_compute; reflexivity).
    assert (PAE : PAEF_BLOCK + 12 <= AddrUS.img_hi) by (unfold PAEF_BLOCK; apply Z.leb_le; vm_compute; reflexivity).
    assert (PAL : AddrUS.img_lo <= PAEF_BLOCK) by (unfold PAEF_BLOCK; apply Z.leb_le; vm_compute; reflexivity).
    destruct NL9 as (V9 & REL9 & WF9 & CH9 & SCR9 & HP9 & C6B9 & AEF9 & SO9 & PAY9 & CFG9 & IB19 & IB29 & IB39 & ERR9 & UP9 & UR9
                     & SYS9 & SB9 & MEMI9 & ST9 & AUX9 & GZB9).
    pose proof SCR9 as (TIN9 & TOUT9 & T39 & T49 & LA0 & q1 & q2 & q3 & q4 & B1 & B2 & B3 & B4 & k1 & k2 & k3 & ELA9 & SCC9 & K1 & K2 & K3).
    pose proof (proj1 (rw_cells_app psegsUS _ _ [_] _) SCC9) as [SINq SCCq]. cbn [cells_size csize Nat.add] in SCCq.
    pose proof (proj1 (rw_cells_app psegsUS _ _ [_] _) SCCq) as [SOUTq _].
    replace (PDSL_STATICS + 8 + Z.of_nat 8) with (PDSL_STATICS + 16) in SOUTq by lia.
    assert (IN1q : In (q1, B1, 8208) LB9).
    { subst LB9. apply in_or_app; right; apply in_or_app; left; rewrite ELA9; apply in_or_app; right; clear; cbn; tauto. }
    assert (IN2q : In (q2, B2, 16400) LB9).
    { subst LB9. apply in_or_app; right; apply in_or_app; left; rewrite ELA9; apply in_or_app; right; clear; cbn; tauto. }
    assert (IN3q : In (q3, B3, 32784) LB9).
    { subst LB9. apply in_or_app; right; apply in_or_app; left; rewrite ELA9; apply in_or_app; right; clear; cbn; tauto. }
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP9 IN1q) as (Y1 & Y2 & Y3 & Y4 & Y5). cbn in Y1, Y2, Y3, Y4, Y5.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP9 IN2q) as (Z1 & Z2 & Z3 & Z4 & Z5). cbn in Z1, Z2, Z3, Z4, Z5.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP9 IN3q) as (W1 & W2 & W3 & W4 & W5). cbn in W1, W2, W3, W4, W5.
    assert (EB1 : B1 = A1).
    { assert (E : B1 + 16 = A1 + 16).
      { apply (rw_cells_C8_lit_eqSU1 m9 (PDSL_STATICS + 8)); [exact SINq| exact SIN9| clear - Y1 Y4 AH; lia| exact RA1]. }
      lia. }
    assert (EB2 : B2 = A2).
    { assert (E : B2 + 16 = A2 + 16).
      { apply (rw_cells_C8_lit_eqSU1 m9 (PDSL_STATICS + 16)); [exact SOUTq| exact SOUT9| clear - Z1 Z4 AH; lia| exact RA2]. }
      lia. }
    subst B1 B2. clear SINq SOUTq SCCq.
     
    set (S := [(A2 + 16, A2 + 16 + 16384)]).
    assert (RPX : USpPres.rpres LB9 SPD (PA_minvR.armX (ac_lo F) (ac_sp F) S) m9 m').
    { eapply USpPres.rpres_weaken; [exact RP| lia| intros b Hb; exact Hb|].
      intros a X. unfold ZcStmtDU.zcX in X. unfold PA_minvR.armX.
      destruct X as [X|[X|[[X _]|X]]].
      - right; left. exists (A2 + 16, A2 + 16 + 16384). split; [left; reflexivity| cbn; lia].
      - left; left. unfold SPD, SU_DS_FRAME, SU_DS_SAVES_OFF, ARM_STACK_SU in *. lia.
      - exfalso. exact (X eq_refl).
      - right; right. exact X. }
    assert (SIx : PA_minv.scr_ivs LA9 S).
    { intros iv [<-|[]]. exists (q2, A2, 16400). rewrite ELA9, scr_tail4_U1. split; [right; left; reflexivity| cbn; lia]. }
     
    assert (NXS : forall A n, SPD <= A -> A + n <= SPD + 128 \/ SPD + 136 <= A ->
              forall a, A <= a < A + n -> ~ ZcStmtDU.zcX (A2 + 16) dl (SPD + 128) 0 a).
    { intros A n HA HN a Ha X. unfold ZcStmtDU.zcX in X.
      destruct X as [X|[X|[[X _]|X]]]; [| | exact (X eq_refl)|].
      - clear - Z4 ALO ALS AL HA Ha X DLR. unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *. lia.
      - clear - HN Ha X. lia.
      - clear - PAE IMGH ALO ALS AL HA Ha X. unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *. lia. }
    assert (FLOx : rw_cells psegsUS m' SPD [CB 128 lo1]).
    { eapply USpPres.rpres_rw_cells; [exact RP| exact FLO9| left; lia|]. apply NXS; [lia| left; cbn; lia]. }
    assert (HBx : rw_cells psegsUS m' (SPD + 136) [CB 112 hi1]).
    { eapply USpPres.rpres_rw_cells; [exact RP| exact HB9| left; lia|]. apply NXS; [lia| right; lia]. }
    assert (SVx : rw_cells psegsUS m' (SPD + SU_DS_SAVES_OFF) (map C8 sv)).
    { eapply USpPres.rpres_rw_cells; [exact RP| exact SV9| left; unfold SU_DS_SAVES_OFF; lia|].
      apply NXS; [unfold SU_DS_SAVES_OFF; lia| right; unfold SU_DS_SAVES_OFF; lia]. }
    assert (Vx : VAT psegsUS m' (ac_sp F + SU_V_OFF) c9).
    { unfold VAT in *. eapply USpPres.rpres_rw_cells; [exact RP| exact V9| left; unfold SPD, SU_V_OFF, SU_DS_FRAME in *; lia|].
      apply NXS; [unfold SPD, SU_V_OFF, SU_DS_FRAME in *; lia| right; unfold SPD, SU_V_OFF, SU_DS_FRAME in *; lia]. }
    assert (STx : stk psegsUS m' (ac_lo F) (ac_sp F)).
    { pose proof (stk_of_rw_cells psegsUS m' _ _ FLOx) as S1. pose proof (stk_of_rw_cells psegsUS m' _ _ DLC') as S2.
      pose proof (stk_of_rw_cells psegsUS m' _ _ HBx) as S3. pose proof (stk_of_rw_cells psegsUS m' _ _ SVx) as S4.
      cbn [cells_size csize] in S1, S2, S3. rewrite cs_mapC8_U1, LSV in S4.
      eapply (stk_merge psegsUS m' _ SPD); [exact ST'| | unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *; lia].
      eapply (stk_merge psegsUS m' _ (SPD + 128)); [exact S1| | unfold SPD, SU_DS_FRAME in *; lia].
      eapply (stk_merge psegsUS m' _ (SPD + 136)); [replace (SPD + 136) with (SPD + 128 + Z.of_nat 8) by (cbn; lia); exact S2|
        | unfold SPD, SU_DS_FRAME in *; lia].
      eapply (stk_merge psegsUS m' _ (SPD + 248)); [replace (SPD + 248) with (SPD + 136 + Z.of_nat 112) by (cbn; lia); exact S3|
        | unfold SPD, SU_DS_FRAME in *; lia].
      replace (ac_sp F) with (SPD + SU_DS_SAVES_OFF + Z.of_nat (8 * 13)) by (unfold SPD, SU_DS_FRAME, SU_DS_SAVES_OFF in *; cbn; lia).
      unfold SU_DS_SAVES_OFF in S4 |- *. exact S4. }
     
    assert (D1E : exists n1, d1 = sd_alloc_n d9 n1) by (exists (d_alloc_n d1); exact DQ).
    destruct D1E as [n1 ->]. clear DQ.
    change (d_alloc_n (sd_alloc_n d9 n1)) with n1 in AN.
    set (eF := if OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.has_deny L then DslZlibS.ENOMEM else zt_errno (d_t d9)).
    set (dE := sd_t d9 (DslZlibS.zt_set_errno (d_t d9) eF)).
    assert (EDX : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksSFacts.zc_errno_fix L (sd_alloc_n d9 n1) = sd_alloc_n dE n1).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksSFacts.zc_errno_fix, dE, eF.
      destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.has_deny L).
      - reflexivity.
      - pose proof OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksSFacts.zt_set_errno_same as ZS.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksSFacts.zt_set_errno_same_stmt in ZS. rewrite ZS.
        destruct d9; reflexivity. }
    rewrite EDX.
    assert (LRE : librep m9 dE (pws c9) LA9 LBL9).
    { unfold dE, eF. destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.has_deny L).
      - eapply (LR_TSYS m9 m9 d9 (sd_t d9 (DslZlibS.zt_set_errno (d_t d9) DslZlibS.ENOMEM)) (pws c9) LA9 LBL9
                  (DslZlibS.zt_sys (d_t d9)) DslZlibS.ENOMEM LR9).
        all: lazymatch goal with
             | |- (_ <= _ < _)%Z => unfold DslZlibS.ENOMEM; lia
             | |- forall _, _ => intros a _; reflexivity
             | |- d_t _ = _ =>
                 change (d_t (sd_t d9 (DslZlibS.zt_set_errno (d_t d9) DslZlibS.ENOMEM)))
                   with (DslZlibS.zt_set_errno (d_t d9) DslZlibS.ENOMEM);
                 f_equal; try (destruct (d_t d9); reflexivity)
             | |- _ => reflexivity
             end.
      - assert (EZ : forall t : DslZlibS.zt, DslZlibS.zt_set_errno t (DslZlibS.zt_errno t) = t) by (intros []; reflexivity).
        assert (ED : forall D : DS, sd_t D (d_t D) = D) by (intros []; reflexivity).
        rewrite EZ, ED. exact LR9. }
    assert (ERRx : rw_cells psegsUS m' RERRNO [C4 (Z_to_bv 64 (zt_errno (d_t dE)))]).
    { change (zt_errno (d_t dE)) with eF. revert ERR'. unfold eF.
      destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.has_deny L); intros ERR'; exact ERR'. }
    pose proof (mf_alloc_n _ _ _ MF09) as AN0.
    assert (WFx : vm_wf (sd_alloc_n dE n1)).
    { assert (VA9 : 0 <= d_alloc_n d9 < 2^31) by (destruct WF9; assumption).
      pose proof WF9 as W. destruct W. constructor; cbn; try assumption.
      clear - AN AN0 RM2 VA9. unfold ZcStmtDU.ZC_TICKS, ARM_TICKS_MAX in *. lia. }
     
    assert (NE12 : q2 <> q1).
    { pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP9) as ND. subst LB9. rewrite ELA9 in ND.
      exact (scr_ids_U1 _ _ _ q1 q2 q3 q4 A1 A2 B3 B4 ND). }
    assert (NE32 : q3 <> q2).
    { pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP9) as ND. subst LB9. rewrite ELA9 in ND.
      exact (scr_ids32_U1 _ _ _ q1 q2 q3 q4 A1 A2 B3 B4 ND). }
    pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP9 IN1q IN2q ltac:(cbn; intros E; apply NE12; symmetry; exact E))
      as DJ12. cbn in DJ12.
    pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP9 IN3q IN2q ltac:(cbn; exact NE32)) as DJ32. cbn in DJ32.
    assert (NXB : forall A n, A + n <= A2 \/ A2 + 16400 <= A -> A + n <= ATOP -> (A + n <= AddrUS.img_lo \/ AddrUS.img_hi <= A) ->
              forall a, A <= a < A + n -> ~ ZcStmtDU.zcX (A2 + 16) dl (SPD + 128) 0 a).
    { intros A n HA HT HI a Ha X. unfold ZcStmtDU.zcX in X.
      destruct X as [X|[X|[[X _]|X]]]; [| | exact (X eq_refl)|].
      - clear - HA Ha X DLR. lia.
      - clear - HT Ha X ALO ALS AL. unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *. lia.
      - clear - HI Ha X PAE PAL. lia. }
    assert (SCCx : rw_cells psegsUS m' (PDSL_STATICS + 8)
                     [C8 (Z_to_bv 64 (A1 + 16)); C8 (Z_to_bv 64 (A2 + 16)); C8 (Z_to_bv 64 (B3 + 16)); C8 (Z_to_bv 64 (B4 + 16))]).
    { eapply USpPres.rpres_rw_cells; [exact RP| exact SCC9| |].
      - right; left. unfold RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP, PDSL_STATICS. cbn. lia.
      - intros a Ha X. cbn in Ha. unfold ZcStmtDU.zcX in X. destruct X as [X|[X|[[X _]|X]]]; [| | exact (X eq_refl)|].
        + assert (PSL : AddrUS.img_lo <= PDSL_STATICS) by (unfold PDSL_STATICS; apply Z.leb_le; vm_compute; reflexivity).
          clear - Z5 Ha X DLR STI PSL. lia.
        + clear - Ha X STI IMGH ALO ALS AL. unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *. lia.
        + clear - Ha X. unfold PAEF_BLOCK, PDSL_STATICS in *. cbn in *. lia. }
    assert (K1x : rw_cells psegsUS m' (A1 + 16) [CB 8192 k1]).
    { eapply USpPres.rpres_rw_cells; [exact RP| exact K1| right; right; exists (q1, A1, 8208); split; [exact IN1q|]|].
      - cbn [blk_addr blk_size fst snd]. rewrite cs8192_U1. clear. lia.
      - rewrite cs8192_U1. apply NXB; [clear - DJ12; lia| clear - Y4; lia| clear - Y5; lia]. }
    assert (K3x : rw_cells psegsUS m' (B3 + 16) [CB 32768 k3]).
    { eapply USpPres.rpres_rw_cells; [exact RP| exact K3| right; right; exists (q3, B3, 32784); split; [exact IN3q|]|].
      - cbn [blk_addr blk_size fst snd]. rewrite cs32768_U1. clear. lia.
      - rewrite cs32768_U1. apply NXB; [clear - DJ32; lia| clear - W4; lia| clear - W5; lia]. }
    pose proof (rw_cells_split_CB psegsUS m9 (A2 + 16) [] 16384 k2 [] [Z.to_nat dl; Z.to_nat (16384 - dl)]%nat ltac:(exact K2)
                  (sum16384_U1 dl DLR)) as KS2.
    cbn [mk_CB_cells app] in KS2.
    lazymatch type of KS2 with rw_cells _ _ _ (CB _ ?b1 :: CB _ ?b2 :: _) => set (jd := b1) in KS2; set (jr := b2) in KS2 end.
    pose proof (proj1 (rw_cells_app psegsUS _ _ [CB (Z.to_nat dl) jd] _) KS2) as [_ RPG9]. cbn [cells_size csize] in RPG9.
    rewrite Nat.add_0_r, Z2Nat.id in RPG9 by lia.
    assert (RPGx : rw_cells psegsUS m' (A2 + 16 + dl) [CB (Z.to_nat (16384 - dl)) jr]).
    { eapply USpPres.rpres_rw_cells; [exact RP| exact RPG9| right; right; exists (q2, A2, 16400); split; [exact IN2q|]|].
      { cbn [blk_addr blk_size fst snd cells_size csize]. rewrite Nat.add_0_r, Z2Nat.id by lia. lia. }
      intros a Ha X. cbn [cells_size csize] in Ha. rewrite Nat.add_0_r, Z2Nat.id in Ha by lia. unfold ZcStmtDU.zcX in X.
      destruct X as [X|[X|[[X _]|X]]]; [| | exact (X eq_refl)|].
      - clear - Ha X. lia.
      - clear - Z4 Ha X ALO ALS AL. unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *. lia.
      - clear - Z5 Ha X PAE PAL DLR. lia. }
    assert (OLN : 0 <= zlength out) by (unfold zlength; lia).
    assert (PGx : rw_cells psegsUS m' (A2 + 16) [CB 16384 (cells_bytes [CB (length out) (to_bytes out);
                    CB (Z.to_nat (dl - zlength out)) junk'; CB (Z.to_nat (16384 - dl)) jr])]).
    { assert (P3 : rw_cells psegsUS m' (A2 + 16) ([] ++ [CB (length out) (to_bytes out); CB (Z.to_nat (dl - zlength out)) junk';
                     CB (Z.to_nat (16384 - dl)) jr] ++ [])).
      { cbn [app]. apply (proj2 (rw_cells_app psegsUS _ _ [_; _] _)). split; [exact OUT'|].
        cbn [cells_size csize Nat.add]. replace (A2 + 16 + Z.of_nat (length out + (Z.to_nat (dl - zlength out) + 0))) with (A2 + 16 + dl).
        - exact RPGx.
        - unfold zlength in *. rewrite Nat.add_0_r, Nat2Z.inj_add, Z2Nat.id by lia. lia. }
      pose proof (rw_cells_merge psegsUS m' _ [] _ [] P3) as P1. cbn [app] in P1.
      replace (cells_size [CB (length out) (to_bytes out); CB (Z.to_nat (dl - zlength out)) junk'; CB (Z.to_nat (16384 - dl)) jr])
        with 16384%nat in P1.
      - exact P1.
      - cbn [cells_size csize]. replace (length out) with (Z.to_nat (zlength out)) by (unfold zlength; lia).
        symmetry. apply page3_U1; lia. }
    assert (SCRx : scratch_ok m' (sd_alloc_n dE n1) LA9).
    { unfold scratch_ok. split; [exact TIN9|]. split; [exact TOUT9|]. split; [exact T39|]. split; [exact T49|].
      exists LA0, q1, q2, q3, q4, A1, A2, B3, B4, k1, (cells_bytes [CB (length out) (to_bytes out);
        CB (Z.to_nat (dl - zlength out)) junk'; CB (Z.to_nat (16384 - dl)) jr]), k3.
      split; [exact ELA9|]. split; [exact SCCx|]. split; [exact K1x|]. split; [exact PGx| exact K3x]. }
    assert (MCx : MemInvSUc librep hp F (sd_alloc_n dE n1) st' m' c9).
    { eapply (PA_minvR.minvc_close_lib librep hp LR_FRAME_S LR_VM F dE (sd_alloc_n dE n1) st st' m9 m' S c9 c9 LA9 LBL9);
        first [ exact V9 | exact REL9 | exact WF9 | exact CH9 | exact HP9 | exact LRE | exact PAY9 | exact CFG9 | exact IB19 | exact IB29
              | exact IB39 | exact UP9 | exact UR9 | exact SO9 | exact SYS9 | exact SB9 | exact GZB9 | exact AOK | exact RPX | exact SIx
              | exact MI' | exact STx | exact SO' | exact HP' | exact BRK' | exact AEF' | exact ERRx | exact AUX' | exact SCRx | exact Vx
              | exact WFx | reflexivity
              | (pose proof WF9 as W; destruct W; constructor; cbn; assumption) ]. }
    assert (DIx : dinv (sd_alloc_n dE n1)).
    { pose proof DI9 as DD. destruct DD as [DW DL DA DH DB DI]. constructor.
      - exact WFx.
      - exact DL.
      - exact DA.
      - exact DH.
      - exact DB.
      - change (d_blocks (sd_alloc_n dE n1)) with (d_blocks d9). change (d_alloc_n (sd_alloc_n dE n1)) with n1.
        eapply ids_ok_mono; [exact DI| lia]. }
    assert (MF9x : mf ZcStmtDU.ZC_TICKS d9 (sd_alloc_n dE n1)).
    { pose proof (DinvKeepD.dinv_pc d9 DI9) as PC9.
      constructor; cbn; try reflexivity; try (unfold ZcStmtDU.ZC_TICKS in *; lia); try (exists []; reflexivity); try (apply N.le_refl). }
    pose proof (mf_trans 0 ZcStmtDU.ZC_TICKS d d9 (sd_alloc_n dE n1) MF09 MF9x ltac:(lia) ltac:(unfold ZcStmtDU.ZC_TICKS; lia)) as MFx.
    replace (0 + ZcStmtDU.ZC_TICKS) with ZcStmtDU.ZC_TICKS in MFx by lia.
    assert (PRx : presSU F (winArmSU F) m m').
    { eapply PA_fr_lib.presSU_trans; [exact PR9|].
      exact (PA_minvR.presSU_armR F st LA9 LBL9 m9 m' S HP9 AOK RPX SIx (fun _ _ => I)). }
    pose proof (proj1 (rw_cells_app psegsUS _ _ [_] _) SCCx) as [_ SC2]. cbn [cells_size csize Nat.add] in SC2.
    pose proof (proj1 (rw_cells_app psegsUS _ _ [_] _) SC2) as [SOx _].
    replace (PDSL_STATICS + 8 + Z.of_nat 8) with (PDSL_STATICS + 16) in SOx by lia.
    pose proof (proj1 (rw_cells_app psegsUS _ _ [_] _) OUT') as [O1 _].
    pose proof (rw_cells_bytes_at _ _ _ _ O1) as OBA. cbn [cells_bytes cbytes app] in OBA. rewrite ?app_nil_r in OBA.
    split; [exact MCx|]. split; [exact DIx|]. split; [exact MFx|]. split; [exact PRx|].
    split; [exact FLOx|]. split; [exact HBx|]. split; [exact SVx|]. split; [exact SOx|]. exact OBA.
  Qed.

  

  Lemma compress1U_mid :
    forall (F : actxSU) (d : DS) (st : PState) (sv : list word) (m : mem) (inb : list Z) (A1 A2 dl : Z)
           (dB : DS) (mB : mem) (cB : vmc) (w0 : word) (lo1 hi1 : list byte) (FR : bvmap 5 word) (fc : bv 32)
           (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31 : word),
      suactx_ok F -> length sv = 13%nat ->
      d_alloc_n d + ARM_TICKS_MAX < 2^31 -> d_out_bytes d + ARM_OUT_MAX < 2^62 ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.keep_siteOSU.KEEP_DEPTH_SU GZCLOSE_STACK_SU <= ARM_STACK_SU ->
      frm0 fc ->
      MemInvSUc librep hp F dB st mB cB -> dinv dB -> mf 0 d dB ->
      presSU F (winArmSU F) m mB ->
      rw_cells psegsUS mB (ac_sp F - SU_DS_FRAME) [CB 128 lo1] ->
      rw_cells psegsUS mB (ac_sp F - SU_DS_FRAME + 128) [C8 w0] ->
      rw_cells psegsUS mB (ac_sp F - SU_DS_FRAME + 136) [CB 112 hi1] ->
      rw_cells psegsUS mB (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) (map C8 sv) ->
      rw_cells psegsUS mB (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16))] ->
      rw_cells psegsUS mB (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))] ->
      bytes_at psegsUS mB (A1 + 16) (to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> zlength inb <= 8192 ->
      0 <= A1 + 16 < 2^64 -> 0 <= A2 + 16 < 2^64 ->
      0 <= dl <= 16384 -> GzLocaleP.LOCALE_OK psegsUS m (Z_to_bv 64 RATP) ->
      implM psegsUS (rest1 inb dl dB) st
        (arm_postSU librep hp F 1 d m sv (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP))
        (MS (mkR x1 (Z_to_bv 64 (ac_sp F - SU_DS_FRAME)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) x5 x6 x7
                 (Z_to_bv 64 (ac_sp F + SU_V_OFF)) (Z_to_bv 64 (zlength inb)) x10 x11 x12 x13 x14 x15 x16 x17 (Z_to_bv 64 dl) x19
                 (Z_to_bv 64 SU1_SB) s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31)
            FR (Z_to_bv 64 SU1_DLEN) fc None mB (seg_rom psegsUS)).
  Proof using FLAG HPUT KEEP KEEPFILE KILL LR_FRAME LR_FRAME_S LR_TSYS LR_VM NOTE REP TW ZC.
    intros F d st sv m inb A1 A2 dl dB mB cB w0 lo1 hi1 FR fc
           x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31
           AOK LSV RM2 RM3 KDD FC MCB DIB MFB PRB FLOB HNB HBB SVB SINB SOUTB INBB IBY ILEN RA1 RA2 DLR LOC0.
    pose proof AOK as (A16 & ALO & ALS & AAB & AB47 & INB & PKC).
    set (SPD := ac_sp F - SU_DS_FRAME) in *.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof MCB as (LAB & LBLB & VB & RELB & WFB & CHB & SCRB & HPB & C6BB & LRB & AEFB & SOB & PAYB & CFGB & IB1B & IB2B & IB3B
                       & ERRB & UPB & URB & SYSB & SBB & MEMIB & STB & AUXB & GZBB).
    unfold rest1.
     
    assert (IMGH : AddrUS.img_hi <= 140735332483072) by (apply Z.leb_le; vm_compute; reflexivity).
    apply PA_fr_lib.implM_prefix'.
    eapply (su1_s5 _ SPD w0 mB FR fc).
    { unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *. clear - ALO ALS AL IMGH. lia. }
    { unfold SPD, SU_DS_FRAME, SU_TR_FRAME in *. clear - AAB AB47. lia. }
    { unfold SPD, SU_DS_FRAME in *. clear - A16. lia. }
    { exact MEMIB. }
    { exact HNB. }
    intros m7 MU7 WM7 MI7 HN7.
    set (W7 := [(SPD + 128, SPD + 136)]) in MU7.
    assert (ST7 : stk psegsUS m7 (ac_lo F) (ac_sp F)).
    { destruct (stk_split psegsUS mB (ac_lo F) (SPD + 128) (ac_sp F) STB ltac:(unfold SPD, ARM_STACK_SU, SU_DS_FRAME in *; lia)) as [SL SR].
      destruct (stk_split psegsUS mB (SPD + 128) (SPD + 136) (ac_sp F) SR ltac:(unfold SPD, SU_DS_FRAME in *; lia)) as [_ SR2].
      assert (S1 : stk psegsUS m7 (ac_lo F) (SPD + 128)).
      { eapply stk_transport_disjoint; [exact SL| exact MU7| exact WM7|]. subst W7. cbn. lia. }
      assert (S2 : stk psegsUS m7 (SPD + 128) (SPD + 136)).
      { pose proof (stk_of_rw_cells psegsUS m7 _ _ HN7) as X.
        assert (E8 : SPD + 128 + Z.of_nat (cells_size [C8 (Z_to_bv 64 dl)]) = SPD + 136) by (cbn; lia).
        rewrite E8 in X. exact X. }
      assert (S3 : stk psegsUS m7 (SPD + 136) (ac_sp F)).
      { eapply stk_transport_disjoint; [exact SR2| exact MU7| exact WM7|]. subst W7. cbn. lia. }
      eapply (stk_merge psegsUS m7 _ (SPD + 128)); [exact S1| |unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *; lia].
      eapply (stk_merge psegsUS m7 _ (SPD + 136)); [exact S2| exact S3| unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *; lia]. }
    assert (V7 : VAT psegsUS m7 (ac_sp F + SU_V_OFF) cB).
    { unfold VAT in *. eapply rw_cells_transport; [exact VB| exact MU7| exact WM7|].
      rewrite vcells_size. subst W7. unfold SPD, SU_V_OFF, SU_DS_FRAME in *. cbn. lia. }
    assert (WB7 : PA_fr_lib.wbelow W7 (ac_lo F) (ac_sp F + SU_V_OFF + 648)).
    { subst W7. repeat constructor; cbn; unfold SPD, ARM_STACK_SU, SU_DS_FRAME, SU_V_OFF in *; lia. }
    assert (MC7 : MemInvSUc librep hp F dB st m7 cB).
    { eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F dB dB st mB m7 W7 cB cB);
        first [ exact AOK | exact MCB | exact MU7 | exact WM7 | exact WB7 | exact MI7 | exact ST7 | exact V7 | exact RELB | exact WFB
              | reflexivity | apply Z.le_refl ]. }
    assert (PR7 : presSU F (winArmSU F) m m7).
    { eapply PA_fr_lib.presSU_trans; [exact PRB|].
      eapply (PA_minv.presSU_arm F st LAB LBLB mB m7 _ []); [exact HPB| exact AOK| exact MU7| exact WM7| | intros iv []].
      subst W7. apply PA_minv.wpres_cons_stk; [unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *; lia| unfold SPD, SU_DS_FRAME, SU_DS_SAVES_OFF, ARM_STACK_SU in *; lia|].
      apply PA_minv.wpres_nil. }
    clear VB RELB WFB CHB SCRB HPB C6BB LRB AEFB SOB PAYB CFGB IB1B IB2B IB3B ERRB UPB URB SYSB SBB MEMIB STB AUXB GZBB.
    pose proof MC7 as (LA7 & LBL7 & V7m & REL7 & WF7 & CH7 & SCR7 & HP7 & C6B7 & LR7 & AEF7 & SO7 & PAY7 & CFG7 & IB17 & IB27 & IB37
                       & ERR7 & UP7 & UR7 & SYS7 & SB7 & MEMI7 & ST7m & AUX7 & GZB7).
    pose proof (PA_lib.u8_pre_ofA hp F dB st m7 cB LA7 LBL7 AOK V7m REL7 WF7 CH7 HP7 IB17 IB27 IB37) as (WFC7 & PRE7 & PPOS7 & PTOP7).
    pose proof REL7 as (G1 & G2 & G3 & G4 & G5 & Grest).
    set (PB := to_bytes (d_prog dB)) in *.
    eapply evt_cut; [eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.dsl_u8_spec (ac_sp F + SU_V_OFF) cB PB m7);
                     [exact V7m| rewrite G1; unfold u8ro; exact PAY7| exact MEMI7| exact PRE7]|].
    cbv beta. intros ms8 (y11 & y12 & y13 & m8 & -> & MU8 & WM8 & MI8 & V8 & PB8).
    rewrite (ret_pc_even SU1_RET_U8) by (unfold SU1_RET_U8; cbn; lia).
     
    apply evt_done.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_lib.implMD_run_bind _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD.A26D.choiceD 11));
      [intros st0; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD.A26D.dsl_choice_run|].
    cbv beta zeta.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD.A26D.choiceD.
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD.A26D.u8D dB) as [bch d8] eqn:EU8. cbn [fst snd N.eqb].
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.u8_sim hp (ac_pay F) (ac_cfg F) dB cB REL7 WF7) as S8.
    rewrite EU8 in S8. cbn [fst snd] in S8.
    destruct S8 as (BV & REL8 & WF8 & K78).
    fold PB in BV. subst bch.
    set (b8 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_val cB PB) in *.
    set (pc8 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_pc cB) in *.
    pose proof K78 as (K8P & K8C & K8F & K8H & K8T & K8A & K8B & K8S & K8N & K8O & K8W & K8D & K8TE).
    assert (ST8 : stk psegsUS m8 (ac_lo F) (ac_sp F)).
    { eapply stk_transport_disjoint; [exact ST7m| exact MU8| exact WM8|]. cbn. unfold SU_V_OFF in *. lia. }
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.u8D_prstep dB) as PS78. rewrite EU8 in PS78. cbn [snd] in PS78.
    pose proof (prstep_stepsU1 _ _ PS78) as SS8.
    assert (MC8 : MemInvSUc librep hp F d8 st m8 (set_pc cB pc8)).
    { eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F dB d8 st m7 m8
                [(ac_sp F + SU_V_OFF + 16, ac_sp F + SU_V_OFF + 24)] cB (set_pc cB pc8));
        first [ exact AOK | exact MC7 | exact MU8 | exact WM8 | exact MI8 | exact ST8 | exact V8 | exact REL8 | exact WF8 | exact SS8
              | (rewrite SS8; apply Z.le_refl)
              | (destruct cB; reflexivity)
              | assumption
              | (repeat constructor; cbn; unfold SU_V_OFF, ARM_STACK_SU, SU_DS_FRAME in *; lia) ]. }
    pose proof (DinvKeepD.dinv_pc dB DIB) as PCB.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.prstep_mf _ _ PS78 PCB) as MFB8.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.prstep_dinv _ _ PS78 PCB DIB) as DI8.
    assert (B8R : 0 <= b8 < 256) by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_val_range).
    assert (LVE : -1 + Z.of_N (Z.to_N b8 mod 11) = b8 mod 11 - 1).
    { rewrite N2Z.inj_mod, Z2N.id by lia. change (Z.of_N 11) with 11. lia. }
    rewrite LVE.
    assert (PR8 : presSU F (winArmSU F) m m8).
    { eapply PA_fr_lib.presSU_trans; [exact PR7|].
      eapply (PA_minv.presSU_arm F st LA7 LBL7 m7 m8 _ []); [exact HP7| exact AOK| exact MU8| exact WM8| | intros iv []].
      apply PA_minv.wpres_cons_V; [unfold SU_V_OFF in *; lia| unfold SU_V_OFF in *; lia|].
      apply PA_minv.wpres_nil. }
     
    clear V7m REL7 WF7 CH7 SCR7 HP7 C6B7 LR7 AEF7 SO7 PAY7 CFG7 IB17 IB27 IB37 ERR7 UP7 UR7 SYS7 SB7 MEMI7 AUX7 GZB7.
    pose proof MC8 as (LA8 & LBL8 & V8m & REL8m & WF8m & CH8m & SCR8 & HP8 & C6B8 & LR8 & AEF8 & SO8 & PAY8 & CFG8 & IB18 & IB28
                       & IB38 & ERR8 & UP8 & UR8 & SYS8 & SB8 & MEMI8 & ST8m & AUX8 & GZB8).
    pose proof (PA_lib.u8_pre_ofA hp F d8 st m8 (set_pc cB pc8) LA8 LBL8 AOK V8m REL8m WF8m CH8m HP8 IB18 IB28 IB38) as (WFC8 & PRE8 & PPOS8 & PTOP8).
    pose proof REL8m as (E81 & E82 & E83 & E84 & E85 & _).
    pose proof REL8m as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & EB8 & ENB8).
    set (P8 := to_bytes (d_prog d8)) in *.
    assert (PB8' : u8ro psegsUS m8 (mv_prog (set_pc cB pc8)) P8) by (rewrite E81; exact PAY8).
    assert (FOK8 : dsl_flag_spec_r2.flag_ok (set_pc cB pc8)).
    { pose proof (vw_bits _ WF8m) as RB. pose proof (vw_nbits _ WF8m) as RNB. unfold dsl_flag_spec_r2.flag_ok. rewrite EB8, ENB8. lia. }
    destruct (stk_split _ _ _ SPD _ ST8m ltac:(unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *; lia)) as [STlo8 SThi8].
    pose proof (PA_model.flag_sim hp (ac_pay F) (ac_cfg F) d8 (set_pc cB pc8) REL8m WF8m) as (FV9 & REL9 & WF9 & DK9).
    pose proof (PA_model.flagD_mf d8 (DinvKeepD.dinv_pc d8 DI8)) as MF9. pose proof (PA_model.flagD_dinv d8 DI8) as DI9.
    eapply (PA_lib.implMD_run_bind _ PA_model.flagD); [intros st0; apply PA_model.dsl_flag_run|].
    set (wb2 := fst (PA_model.flagD d8)) in *. set (d9 := snd (PA_model.flagD d8)) in *.
    apply PA_fr_lib.implM_prefix'.
    apply su1_s6.
    eapply evt_cut.
    { eapply (FLAG SPD (ac_sp F + SU_V_OFF) (set_pc cB pc8) P8 (ac_lo F) m8 FR fc);
        [exact V8m| exact PB8'| exact MEMI8| exact PRE8| exact FOK8| exact STlo8| unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *; lia
        | unfold SPD, SU_DS_FRAME, SU_V_OFF, ARM_STACK_SU in *; lia
        | clear - E81 E82 PTOP8 ALO; unfold zlength in *; lia]. }
    cbv beta. intros ms9 (y91 & y911 & y912 & y913 & m9 & -> & MU9 & WM9 & MI9 & V9 & PB9 & STlo9).
    rewrite (ret_pc_even SU1_RET_FLAGB) by (unfold SU1_RET_FLAGB; cbn; lia).
    rewrite <- FV9.
    set (c9 := dsl_flag_spec_r2.flag_vmc (set_pc cB pc8) P8) in *.
    assert (ST9 : stk psegsUS m9 (ac_lo F) (ac_sp F))
      by (eapply stk_merge; [exact STlo9| eapply stk_transport_disjoint; [exact SThi8| exact MU9| exact WM9| cbn; unfold SPD, SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU in *; lia]
          | unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *; lia]).
    assert (DST9 : d_steps d9 = d_steps d8)
      by exact (af_steps _ _ (mf_arm_frame 0 d8 d9 MF9 ltac:(first [ (unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia) | (vm_compute; discriminate) ]))).
    pose proof DK9 as (KP9 & KC9 & KFE9 & KH9 & KT9 & KA9 & KB9 & KS9 & KN9 & KOB9 & KOW9 & KDG9 & KTE9).
    assert (MC9 : MemInvSUc librep hp F d9 st m9 c9).
    { eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d8 d9 st m8 m9 _ (set_pc cB pc8) c9 AOK MC8 MU9 WM9);
        try first [exact MI9| exact ST9| exact V9| exact REL9| exact WF9| exact KA9| exact KH9| exact KT9| exact KB9| exact KP9| exact KC9
                  | exact KS9| exact KN9| exact DST9| exact (Z.eq_le_incl _ _ (eq_sym DST9))
                  | (subst c9; unfold dsl_flag_spec_r2.flag_vmc; vmcbn; reflexivity)].
      unfold PA_fr_lib.wbelow.
      apply Forall_cons; [cbn [fst snd]; unfold SPD, SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU in *; lia|].
      apply Forall_cons; [cbn [fst snd]; unfold SPD, SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU in *; lia|].
      apply Forall_cons; [cbn [fst snd]; unfold SPD, SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU in *; lia|].
      apply Forall_nil. }
    assert (PR9 : presSU F (winArmSU F) m m9).
    { eapply PA_fr_lib.presSU_trans; [exact PR8|].
      eapply (PA_minv.presSU_arm F st LA8 LBL8 m8 m9 _ []); [exact HP8| exact AOK| exact MU9| exact WM9| | intros iv []].
      apply PA_minv.wpres_cons_V; [unfold SU_V_OFF in *; lia| unfold SU_V_OFF in *; lia|].
      apply PA_minv.wpres_cons_V; [unfold SU_V_OFF in *; lia| unfold SU_V_OFF in *; lia|].
      apply PA_minv.wpres_cons_stk; [unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *; lia| unfold SPD, SU_DS_FRAME, SU_DS_SAVES_OFF, ARM_STACK_SU in *; lia|].
      apply PA_minv.wpres_nil. }
     
    assert (STI : PDSL_STATICS + 88 <= AddrUS.img_hi) by (unfold PDSL_STATICS; apply Z.leb_le; vm_compute; reflexivity).
    assert (SIN9 : rw_cells psegsUS m9 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16))]).
    { eapply rw_cells_transport; [eapply rw_cells_transport; [eapply rw_cells_transport; [exact SINB| exact MU7| exact WM7|]| exact MU8| exact WM8|]
                                 | exact MU9| exact WM9|].
      all: try (subst W7); cbn; clear - STI IMGH AL ALO ALS A16; unfold SU_V_OFF, SPD, SU_DS_FRAME, ARM_STACK_SU in *; lia. }
    assert (SOUT9 : rw_cells psegsUS m9 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]).
    { eapply rw_cells_transport; [eapply rw_cells_transport; [eapply rw_cells_transport; [exact SOUTB| exact MU7| exact WM7|]| exact MU8| exact WM8|]
                                 | exact MU9| exact WM9|].
      all: try (subst W7); cbn; clear - STI IMGH AL ALO ALS A16; unfold SU_V_OFF, SPD, SU_DS_FRAME, ARM_STACK_SU in *; lia. }
     
    eapply (su1_s7 _ SPD (Z.b2z wb2) b8 (A1 + 16) (A2 + 16) m9 FR fc).
    { destruct wb2; cbn; lia. }
    { exact B8R. }
    { unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *. clear - ALO ALS AL IMGH. lia. }
    { unfold SPD, SU_DS_FRAME, SU_TR_FRAME in *. clear - AAB AB47. lia. }
    { exact RA1. }
    { exact RA2. }
    { exact MI9. }
    { rewrite <- su1_page_in. unfold SU1_SB. exact SIN9. }
    { rewrite <- su1_page_out. unfold SU1_SB. exact SOUT9. }
    +  
      intros FL0. assert (EWB2 : wb2 = false) by (destruct wb2; [cbn in FL0; lia| reflexivity]).
      apply evt_done. rewrite EWB2. cbv beta iota.
      clear V8m REL8m WF8m CH8m SCR8 HP8 C6B8 LR8 AEF8 SO8 PAY8 CFG8 IB18 IB28 IB38 ERR8 UP8 UR8 SYS8 SB8 MEMI8 ST8m AUX8 GZB8.
      pose proof MC9 as (LA9 & LBL9 & V9m & REL9m & WF9m & CH9m & SCR9 & HP9 & C6B9 & LR9 & AEF9 & SO9 & PAY9 & CFG9 & IB19 & IB29
                         & IB39 & ERR9 & UP9 & UR9 & SYS9 & SB9 & MEMI9 & ST9m & AUX9 & GZB9).
      pose proof SCR9 as (TIN9 & TOUT9 & T39 & T49 & LA0 & q1 & q2 & q3 & q4 & B1 & B2 & B3 & B4 & k1 & k2 & k3 & ELA9 & SCC9 & K1 & K2 & K3).
      pose proof (proj1 (rw_cells_app psegsUS _ _ [_] _) SCC9) as [SINq SCCq]. cbn [cells_size csize Nat.add] in SCCq.
      pose proof (proj1 (rw_cells_app psegsUS _ _ [_] _) SCCq) as [SOUTq _].
      replace (PDSL_STATICS + 8 + Z.of_nat 8) with (PDSL_STATICS + 16) in SOUTq by lia.
      clear SCCq.
      set (LB9 := ac_lb F ++ LA9 ++ LBL9) in *.
      assert (IN1q : In (q1, B1, 8208) LB9).
      { subst LB9. apply in_or_app; right; apply in_or_app; left; rewrite ELA9; apply in_or_app; right; clear; cbn; tauto. }
      assert (IN2q : In (q2, B2, 16400) LB9).
      { subst LB9. apply in_or_app; right; apply in_or_app; left; rewrite ELA9; apply in_or_app; right; clear; cbn; tauto. }
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP9 IN1q) as (Y1 & Y2 & Y3 & Y4 & Y5). cbn in Y1, Y2, Y3, Y4, Y5.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP9 IN2q) as (Z1 & Z2 & Z3 & Z4 & Z5). cbn in Z1, Z2, Z3, Z4, Z5.
      assert (EB1 : B1 = A1).
      { assert (E : B1 + 16 = A1 + 16).
        { apply (rw_cells_C8_lit_eqSU1 m9 (PDSL_STATICS + 8)); [exact SINq| exact SIN9| clear - Y1 Y4 AH; lia| exact RA1]. }
        lia. }
      assert (EB2 : B2 = A2).
      { assert (E : B2 + 16 = A2 + 16).
        { apply (rw_cells_C8_lit_eqSU1 m9 (PDSL_STATICS + 16)); [exact SOUTq| exact SOUT9| clear - Z1 Z4 AH; lia| exact RA2]. }
        lia. }
      subst B1 B2. clear SINq SOUTq.
      assert (NE12 : q2 <> q1).
      { pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP9) as ND. subst LB9. rewrite ELA9 in ND.
        exact (scr_ids_U1 _ _ _ q1 q2 q3 q4 A1 A2 B3 B4 ND). }
      pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP9 IN1q IN2q ltac:(cbn; intros E; apply NE12; symmetry; exact E))
        as DJ12. cbn in DJ12.
       
      assert (INB9 : bytes_at psegsUS m9 (A1 + 16) (to_bytes inb)).
      { assert (LI : Z.of_nat (length (to_bytes inb)) = zlength inb)
          by (rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.ModelInv.length_to_bytes; reflexivity).
        eapply bytes_at_transport; [eapply bytes_at_transport; [eapply bytes_at_transport; [exact INBB| exact MU7|]| exact MU8|]| exact MU9|].
        all: rewrite LI; try (subst W7); cbn; clear - Y1 Y2 Y3 Y4 Y5 AH AL ALO ALS A16 ILEN; unfold zlength in *;
             unfold SU_V_OFF, SPD, SU_DS_FRAME, ARM_STACK_SU in *; lia. }
      assert (DLC9 : rw_cells psegsUS m9 (SPD + 128) [C8 (Z_to_bv 64 dl)]).
      { eapply rw_cells_transport; [eapply rw_cells_transport; [exact HN7| exact MU8| exact WM8|]| exact MU9| exact WM9|].
        all: cbn; unfold SU_V_OFF, SPD, SU_DS_FRAME in *; lia. }
      assert (FLO9 : rw_cells psegsUS m9 SPD [CB 128 lo1]).
      { eapply rw_cells_transport; [eapply rw_cells_transport; [eapply rw_cells_transport; [exact FLOB| exact MU7| exact WM7|]| exact MU8| exact WM8|]
                                   | exact MU9| exact WM9|].
        all: try (subst W7); cbn; unfold SU_V_OFF, SPD, SU_DS_FRAME in *; lia. }
      assert (HB9 : rw_cells psegsUS m9 (SPD + 136) [CB 112 hi1]).
      { eapply rw_cells_transport; [eapply rw_cells_transport; [eapply rw_cells_transport; [exact HBB| exact MU7| exact WM7|]| exact MU8| exact WM8|]
                                   | exact MU9| exact WM9|].
        all: try (subst W7); cbn; unfold SU_V_OFF, SPD, SU_DS_FRAME in *; lia. }
      assert (SV9 : rw_cells psegsUS m9 (SPD + SU_DS_SAVES_OFF) (map C8 sv)).
      { eapply rw_cells_transport; [eapply rw_cells_transport; [eapply rw_cells_transport; [exact SVB| exact MU7| exact WM7|]| exact MU8| exact WM8|]
                                   | exact MU9| exact WM9|].
        all: try (subst W7); cbn; rewrite cs_mapC8_U1, LSV; unfold SU_V_OFF, SPD, SU_DS_FRAME, SU_DS_SAVES_OFF in *; lia. }
       
      pose proof (rw_cells_split_CB psegsUS m9 (A2 + 16) [] 16384 k2 [] [Z.to_nat dl; Z.to_nat (16384 - dl)]%nat ltac:(exact K2)
                    (sum16384_U1 dl DLR)) as KS2.
      cbn [mk_CB_cells app] in KS2.
      lazymatch type of KS2 with rw_cells _ _ _ (CB _ ?b1 :: CB _ ?b2 :: _) => set (jd := b1) in KS2; set (jr := b2) in KS2 end.
      pose proof (proj1 (rw_cells_app psegsUS _ _ [CB (Z.to_nat dl) jd] _) KS2) as [DPG9 RPG9].
       
      assert (USP : bv_unsigned (Z_to_bv 64 SPD) = SPD)
        by (apply unsU1; unfold SPD, SU_DS_FRAME, SU_TR_FRAME, ARM_STACK_SU in *; clear - ALO ALS AL AAB AB47; lia).
      assert (MF09 : mf 0 d d9).
      { pose proof (mf_trans 0 0 d dB d8 MFB MFB8 ltac:(lia) ltac:(lia)) as M8.
        exact (mf_trans 0 0 d d8 d9 M8 MF9 ltac:(lia) ltac:(lia)). }
      pose proof (mf_alloc_n _ _ _ MF09) as AN09.
      destruct (stk_split psegsUS m9 (ac_lo F) SPD (ac_sp F) ST9m ltac:(unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *; lia)) as [STL9 STH9].
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZcStmtDUE.zc_compress_e ZC d9 st LB9 m9
                    (Z_to_bv 64 SU1_RET_COMPRESS) (Z_to_bv 64 SPD) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) x5 x6 x7
                    (Z_to_bv 64 (ac_sp F + SU_V_OFF)) (Z_to_bv 64 (zlength inb)) x14 x15 x16 x17
                    (Z_to_bv 64 b8) x19 (Z_to_bv 64 SU1_SB) s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31 FR fc
                    (ac_lo F) (ac_ab F) (A2 + 16) (SPD + 128) (A1 + 16) dl inb jd
                    (Z_to_bv 64 (zt_errno (d_t d9)))) as CALL.
      rewrite USP in CALL.
      specialize (CALL HP9 AEF9 ERR9 C6B9 AUX9 MEMI9 STL9 ALO).
      specialize (CALL ltac:(clear - ALS; unfold ZcStmtDU.ZC_STACK_U; unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *; lia)).
      specialize (CALL ltac:(unfold SPD, SU_DS_FRAME, SU_TR_FRAME in *; lia) AB47).
      specialize (CALL ltac:(unfold SPD, SU_DS_FRAME in *; clear - A16; lia) eq_refl ltac:(vm_compute; reflexivity) FC).
      specialize (CALL ltac:(pose proof WF9m as W; destruct W; assumption)).
      specialize (CALL ltac:(pose proof WF9m as W; destruct W; lia)).
      specialize (CALL ltac:(clear - AN09 RM2; unfold ZcStmtDU.ZC_TICKS; unfold ARM_TICKS_MAX in RM2; lia)).
      specialize (CALL ltac:(pose proof WF9m as W; destruct W; assumption)).
      specialize (CALL INB9 IBY ltac:(unfold zlength in *; lia) ltac:(clear - Y1; lia)).
      specialize (CALL DPG9 ltac:(lia) ltac:(clear - Z1; lia) DLC9 ltac:(unfold SPD, SU_DS_FRAME in *; clear - A16; lia)).
      specialize (CALL ltac:(right; right; exists (q1, A1, 8208); split; [exact IN1q| cbn; unfold zlength in *; lia])).
      specialize (CALL ltac:(right; right; exists (q2, A2, 16400); split; [exact IN2q| cbn; lia])).
      specialize (CALL ltac:(left; lia)).
      specialize (CALL ltac:(clear - DJ12 ILEN DLR; unfold zlength in *; lia)).
      specialize (CALL ltac:(right; clear - Z4 ALO ALS AL DLR; unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *; lia)).
      specialize (CALL ltac:(right; clear - Y4 ALO ALS AL ILEN; unfold zlength in *; unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *; lia)).
      specialize (CALL UR9).
      specialize (CALL ltac:(clear - Z5 DLR; lia)).
      specialize (CALL ltac:(right; clear - ALO ALS AL IMGH; unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *; lia)).
      specialize (CALL ltac:(clear - Y5 ILEN; unfold zlength in *; lia)).
      specialize (CALL ltac:(clear - Z4 ALO ALS AL AAB DLR; unfold SPD, SU_DS_FRAME, SU_TR_FRAME, ARM_STACK_SU in *; lia)).
      specialize (CALL ltac:(clear - AAB; unfold SPD, SU_DS_FRAME, SU_TR_FRAME in *; lia)).
      specialize (CALL ltac:(clear - Y4 ALO ALS AL AAB ILEN; unfold zlength in *; unfold SPD, SU_DS_FRAME, SU_TR_FRAME, ARM_STACK_SU in *; lia)).
      set (L := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksSFacts.zlog ZHooksD.req_zc ZHooksD.G0
                  (fun hk => Deflate.compress_m hk dl inb) d9) in CALL.
      set (den := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.has_deny L) in CALL.
      eapply implMD_bind with
        (Q1 := fun (r : Z * list Z * Z * DS) st' ms' =>
                 exists d1 : DS, snd r = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksSFacts.zc_errno_fix L d1 /\
                   (let '(rcv, out, dlen') := fst r in
                    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZcStmtDUE.zc_post_e d9 st LB9 m9 (Z_to_bv 64 (zt_errno (d_t d9))) den
                      (ac_lo F) (ac_ab F) (A2 + 16) dl (SPD + 128) 0
                      (Z_to_bv 64 SU1_RET_COMPRESS) (Z_to_bv 64 SPD) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)
                      (Z_to_bv 64 (ac_sp F + SU_V_OFF)) (Z_to_bv 64 (zlength inb)) (Z_to_bv 64 b8) x19 (Z_to_bv 64 SU1_SB)
                      s5 s6 s7 s8 s9 s10 s11 rcv out dlen' 0 d1 st' ms')).
      { apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksSFacts.zliftZC_implM_of.
        eapply implM_mono; [exact CALL|].
        intros [[[rcv out] dlen'] d1] st' ms' HQ. cbv beta iota in HQ |- *. cbn [fst snd]. exists d1. split; [reflexivity| exact HQ]. }
      intros [[rcv out] dlen'] dX st' ms' (d1 & EDX & HQ). cbn [fst snd] in EDX, HQ.
      destruct HQ as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m' & junk' & -> & BRK'
                      & FRM' & HP' & SO' & DQ & AN & AEF' & MI' & ST' & ERR' & AUX' & OL & OB & OUT' & DLC' & SLC' & RP & RCR & DLE & SLR).
      subst dlen'. rewrite USP in ST', RP.
      assert (NL9 : MemInvSUcNL hp F d9 st m9 c9 LA9 LBL9 (Z_to_bv 64 (zt_errno (d_t d9)))).
      { exact (conj V9m (conj REL9m (conj WF9m (conj CH9m (conj SCR9 (conj HP9 (conj C6B9 (conj AEF9 (conj SO9 (conj PAY9 (conj CFG9
                (conj IB19 (conj IB29 (conj IB39 (conj ERR9 (conj UP9 (conj UR9 (conj SYS9 (conj SB9 (conj MEMI9 (conj ST9m
                (conj AUX9 GZB9)))))))))))))))))))))). }
      destruct (compress1U_close F d st st' sv m A1 A2 dl d9 d1 m9 m' c9 LA9 LBL9 lo1 hi1 L out junk'
                  AOK RM2 NL9 LR9 DI9 MF09 PR9 FLO9 HB9 SV9 LSV SIN9 SOUT9 RA1 RA2 DLR
                  BRK' HP' SO' DQ AN AEF' MI' ST' ERR' AUX' OL OB OUT' DLC' RP)
        as (MCX & DIX & MFX & PRX & FLOX & HBX & SVX & SOX & OBX).
      rewrite <- EDX in MCX, DIX, MFX.
       
      rewrite (ret_pc_even SU1_RET_COMPRESS) by (unfold SU1_RET_COMPRESS; cbn; lia).
      apply PA_fr_lib.implM_prefix'.
      apply su1_s8b.
      exact (compress1U_tail F d sv m inb A2 (-1) rcv ZcStmtDU.ZC_TICKS out dX st' m' c9 lo1 hi1 FR' fc'
               _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
               AOK LSV RM3 KDD FRM' MCX DIX MFX ltac:(unfold ZcStmtDU.ZC_TICKS; lia) PRX FLOX DLC' HBX SVX SOX RA2 OBX OB
               ltac:(clear - OL DLR; lia) RCR ltac:(lia) ltac:(clear - ILEN; unfold zlength in *; lia) RM2 LOC0).
    +  
      intros FL1. assert (EWB2 : wb2 = true) by (destruct wb2; [reflexivity| cbn in FL1; lia]).
      apply evt_done. rewrite EWB2. cbv beta iota.
      clear V8m REL8m WF8m CH8m SCR8 HP8 C6B8 LR8 AEF8 SO8 PAY8 CFG8 IB18 IB28 IB38 ERR8 UP8 UR8 SYS8 SB8 MEMI8 ST8m AUX8 GZB8.
      pose proof MC9 as (LA9 & LBL9 & V9m & REL9m & WF9m & CH9m & SCR9 & HP9 & C6B9 & LR9 & AEF9 & SO9 & PAY9 & CFG9 & IB19 & IB29
                         & IB39 & ERR9 & UP9 & UR9 & SYS9 & SB9 & MEMI9 & ST9m & AUX9 & GZB9).
      pose proof SCR9 as (TIN9 & TOUT9 & T39 & T49 & LA0 & q1 & q2 & q3 & q4 & B1 & B2 & B3 & B4 & k1 & k2 & k3 & ELA9 & SCC9 & K1 & K2 & K3).
      pose proof (proj1 (rw_cells_app psegsUS _ _ [_] _) SCC9) as [SINq SCCq]. cbn [cells_size csize Nat.add] in SCCq.
      pose proof (proj1 (rw_cells_app psegsUS _ _ [_] _) SCCq) as [SOUTq _].
      replace (PDSL_STATICS + 8 + Z.of_nat 8) with (PDSL_STATICS + 16) in SOUTq by lia.
      clear SCCq.
      set (LB9 := ac_lb F ++ LA9 ++ LBL9) in *.
      assert (IN1q : In (q1, B1, 8208) LB9).
      { subst LB9. apply in_or_app; right; apply in_or_app; left; rewrite ELA9; apply in_or_app; right; clear; cbn; tauto. }
      assert (IN2q : In (q2, B2, 16400) LB9).
      { subst LB9. apply in_or_app; right; apply in_or_app; left; rewrite ELA9; apply in_or_app; right; clear; cbn; tauto. }
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP9 IN1q) as (Y1 & Y2 & Y3 & Y4 & Y5). cbn in Y1, Y2, Y3, Y4, Y5.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP9 IN2q) as (Z1 & Z2 & Z3 & Z4 & Z5). cbn in Z1, Z2, Z3, Z4, Z5.
      assert (EB1 : B1 = A1).
      { assert (E : B1 + 16 = A1 + 16).
        { apply (rw_cells_C8_lit_eqSU1 m9 (PDSL_STATICS + 8)); [exact SINq| exact SIN9| clear - Y1 Y4 AH; lia| exact RA1]. }
        lia. }
      assert (EB2 : B2 = A2).
      { assert (E : B2 + 16 = A2 + 16).
        { apply (rw_cells_C8_lit_eqSU1 m9 (PDSL_STATICS + 16)); [exact SOUTq| exact SOUT9| clear - Z1 Z4 AH; lia| exact RA2]. }
        lia. }
      subst B1 B2. clear SINq SOUTq.
      assert (NE12 : q2 <> q1).
      { pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP9) as ND. subst LB9. rewrite ELA9 in ND.
        exact (scr_ids_U1 _ _ _ q1 q2 q3 q4 A1 A2 B3 B4 ND). }
      pose proof (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP9 IN1q IN2q ltac:(cbn; intros E; apply NE12; symmetry; exact E))
        as DJ12. cbn in DJ12.
       
      assert (INB9 : bytes_at psegsUS m9 (A1 + 16) (to_bytes inb)).
      { assert (LI : Z.of_nat (length (to_bytes inb)) = zlength inb)
          by (rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.ModelInv.length_to_bytes; reflexivity).
        eapply bytes_at_transport; [eapply bytes_at_transport; [eapply bytes_at_transport; [exact INBB| exact MU7|]| exact MU8|]| exact MU9|].
        all: rewrite LI; try (subst W7); cbn; clear - Y1 Y2 Y3 Y4 Y5 AH AL ALO ALS A16 ILEN; unfold zlength in *;
             unfold SU_V_OFF, SPD, SU_DS_FRAME, ARM_STACK_SU in *; lia. }
      assert (DLC9 : rw_cells psegsUS m9 (SPD + 128) [C8 (Z_to_bv 64 dl)]).
      { eapply rw_cells_transport; [eapply rw_cells_transport; [exact HN7| exact MU8| exact WM8|]| exact MU9| exact WM9|].
        all: cbn; unfold SU_V_OFF, SPD, SU_DS_FRAME in *; lia. }
      assert (FLO9 : rw_cells psegsUS m9 SPD [CB 128 lo1]).
      { eapply rw_cells_transport; [eapply rw_cells_transport; [eapply rw_cells_transport; [exact FLOB| exact MU7| exact WM7|]| exact MU8| exact WM8|]
                                   | exact MU9| exact WM9|].
        all: try (subst W7); cbn; unfold SU_V_OFF, SPD, SU_DS_FRAME in *; lia. }
      assert (HB9 : rw_cells psegsUS m9 (SPD + 136) [CB 112 hi1]).
      { eapply rw_cells_transport; [eapply rw_cells_transport; [eapply rw_cells_transport; [exact HBB| exact MU7| exact WM7|]| exact MU8| exact WM8|]
                                   | exact MU9| exact WM9|].
        all: try (subst W7); cbn; unfold SU_V_OFF, SPD, SU_DS_FRAME in *; lia. }
      assert (SV9 : rw_cells psegsUS m9 (SPD + SU_DS_SAVES_OFF) (map C8 sv)).
      { eapply rw_cells_transport; [eapply rw_cells_transport; [eapply rw_cells_transport; [exact SVB| exact MU7| exact WM7|]| exact MU8| exact WM8|]
                                   | exact MU9| exact WM9|].
        all: try (subst W7); cbn; rewrite cs_mapC8_U1, LSV; unfold SU_V_OFF, SPD, SU_DS_FRAME, SU_DS_SAVES_OFF in *; lia. }
       
      pose proof (rw_cells_split_CB psegsUS m9 (A2 + 16) [] 16384 k2 [] [Z.to_nat dl; Z.to_nat (16384 - dl)]%nat ltac:(exact K2)
                    (sum16384_U1 dl DLR)) as KS2.
      cbn [mk_CB_cells app] in KS2.
      lazymatch type of KS2 with rw_cells _ _ _ (CB _ ?b1 :: CB _ ?b2 :: _) => set (jd := b1) in KS2; set (jr := b2) in KS2 end.
      pose proof (proj1 (rw_cells_app psegsUS _ _ [CB (Z.to_nat dl) jd] _) KS2) as [DPG9 RPG9].
       
      assert (USP : bv_unsigned (Z_to_bv 64 SPD) = SPD)
        by (apply unsU1; unfold SPD, SU_DS_FRAME, SU_TR_FRAME, ARM_STACK_SU in *; clear - ALO ALS AL AAB AB47; lia).
      assert (MF09 : mf 0 d d9).
      { pose proof (mf_trans 0 0 d dB d8 MFB MFB8 ltac:(lia) ltac:(lia)) as M8.
        exact (mf_trans 0 0 d d8 d9 M8 MF9 ltac:(lia) ltac:(lia)). }
      pose proof (mf_alloc_n _ _ _ MF09) as AN09.
      destruct (stk_split psegsUS m9 (ac_lo F) SPD (ac_sp F) ST9m ltac:(unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *; lia)) as [STL9 STH9].
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZcStmtDUE.zc_compress2_e ZC d9 st LB9 m9
                    (Z_to_bv 64 SU1_RET_COMPRESS2) (Z_to_bv 64 SPD) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) x5 x6 x7
                    (Z_to_bv 64 (ac_sp F + SU_V_OFF)) (Z_to_bv 64 (zlength inb)) x15 x16 x17
                    (Z_to_bv 64 b8) (Z_to_bv 64 (b8 mod 11 - 1)) (Z_to_bv 64 SU1_SB) s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31 FR fc
                    (ac_lo F) (ac_ab F) (A2 + 16) (SPD + 128) (A1 + 16) dl (b8 mod 11 - 1) inb jd
                    (Z_to_bv 64 (zt_errno (d_t d9)))) as CALL.
      rewrite USP in CALL.
      specialize (CALL HP9 AEF9 ERR9 C6B9 AUX9 MEMI9 STL9 ALO).
      specialize (CALL ltac:(clear - ALS; unfold ZcStmtDU.ZC_STACK_U; unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *; lia)).
      specialize (CALL ltac:(unfold SPD, SU_DS_FRAME, SU_TR_FRAME in *; lia) AB47).
      specialize (CALL ltac:(unfold SPD, SU_DS_FRAME in *; clear - A16; lia) eq_refl ltac:(vm_compute; reflexivity) FC).
      specialize (CALL ltac:(pose proof WF9m as W; destruct W; assumption)).
      specialize (CALL ltac:(pose proof WF9m as W; destruct W; lia)).
      specialize (CALL ltac:(clear - AN09 RM2; unfold ZcStmtDU.ZC_TICKS; unfold ARM_TICKS_MAX in RM2; lia)).
      specialize (CALL ltac:(pose proof WF9m as W; destruct W; assumption)).
      specialize (CALL INB9 IBY ltac:(unfold zlength in *; lia) ltac:(clear - Y1; lia)).
      specialize (CALL DPG9 ltac:(lia) ltac:(clear - Z1; lia) DLC9 ltac:(unfold SPD, SU_DS_FRAME in *; clear - A16; lia)).
      specialize (CALL ltac:(clear - B8R; pose proof (Z.mod_pos_bound b8 11 ltac:(lia)); lia)).
      specialize (CALL ltac:(right; right; exists (q1, A1, 8208); split; [exact IN1q| cbn; unfold zlength in *; lia])).
      specialize (CALL ltac:(right; right; exists (q2, A2, 16400); split; [exact IN2q| cbn; lia])).
      specialize (CALL ltac:(left; lia)).
      specialize (CALL ltac:(clear - DJ12 ILEN DLR; unfold zlength in *; lia)).
      specialize (CALL ltac:(right; clear - Z4 ALO ALS AL DLR; unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *; lia)).
      specialize (CALL ltac:(right; clear - Y4 ALO ALS AL ILEN; unfold zlength in *; unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *; lia)).
      specialize (CALL UR9).
      specialize (CALL ltac:(clear - Z5 DLR; lia)).
      specialize (CALL ltac:(right; clear - ALO ALS AL IMGH; unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *; lia)).
      specialize (CALL ltac:(clear - Y5 ILEN; unfold zlength in *; lia)).
      specialize (CALL ltac:(clear - Z4 ALO ALS AL AAB DLR; unfold SPD, SU_DS_FRAME, SU_TR_FRAME, ARM_STACK_SU in *; lia)).
      specialize (CALL ltac:(clear - AAB; unfold SPD, SU_DS_FRAME, SU_TR_FRAME in *; lia)).
      specialize (CALL ltac:(clear - Y4 ALO ALS AL AAB ILEN; unfold zlength in *; unfold SPD, SU_DS_FRAME, SU_TR_FRAME, ARM_STACK_SU in *; lia)).
      set (L := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksSFacts.zlog ZHooksD.req_zc ZHooksD.G0
                  (fun hk => Deflate.compress2_m hk dl inb (b8 mod 11 - 1)) d9) in CALL.
      set (den := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.has_deny L) in CALL.
      eapply implMD_bind with
        (Q1 := fun (r : Z * list Z * Z * DS) st' ms' =>
                 exists d1 : DS, snd r = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksSFacts.zc_errno_fix L d1 /\
                   (let '(rcv, out, dlen') := fst r in
                    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZcStmtDUE.zc_post_e d9 st LB9 m9 (Z_to_bv 64 (zt_errno (d_t d9))) den
                      (ac_lo F) (ac_ab F) (A2 + 16) dl (SPD + 128) 0
                      (Z_to_bv 64 SU1_RET_COMPRESS2) (Z_to_bv 64 SPD) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)
                      (Z_to_bv 64 (ac_sp F + SU_V_OFF)) (Z_to_bv 64 (zlength inb)) (Z_to_bv 64 b8) (Z_to_bv 64 (b8 mod 11 - 1)) (Z_to_bv 64 SU1_SB)
                      s5 s6 s7 s8 s9 s10 s11 rcv out dlen' 0 d1 st' ms')).
      { apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksSFacts.zliftZC_implM_of.
        eapply implM_mono; [exact CALL|].
        intros [[[rcv out] dlen'] d1] st' ms' HQ. cbv beta iota in HQ |- *. cbn [fst snd]. exists d1. split; [reflexivity| exact HQ]. }
      intros [[rcv out] dlen'] dX st' ms' (d1 & EDX & HQ). cbn [fst snd] in EDX, HQ.
      destruct HQ as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m' & junk' & -> & BRK'
                      & FRM' & HP' & SO' & DQ & AN & AEF' & MI' & ST' & ERR' & AUX' & OL & OB & OUT' & DLC' & SLC' & RP & RCR & DLE & SLR).
      subst dlen'. rewrite USP in ST', RP.
      assert (NL9 : MemInvSUcNL hp F d9 st m9 c9 LA9 LBL9 (Z_to_bv 64 (zt_errno (d_t d9)))).
      { exact (conj V9m (conj REL9m (conj WF9m (conj CH9m (conj SCR9 (conj HP9 (conj C6B9 (conj AEF9 (conj SO9 (conj PAY9 (conj CFG9
                (conj IB19 (conj IB29 (conj IB39 (conj ERR9 (conj UP9 (conj UR9 (conj SYS9 (conj SB9 (conj MEMI9 (conj ST9m
                (conj AUX9 GZB9)))))))))))))))))))))). }
      destruct (compress1U_close F d st st' sv m A1 A2 dl d9 d1 m9 m' c9 LA9 LBL9 lo1 hi1 L out junk'
                  AOK RM2 NL9 LR9 DI9 MF09 PR9 FLO9 HB9 SV9 LSV SIN9 SOUT9 RA1 RA2 DLR
                  BRK' HP' SO' DQ AN AEF' MI' ST' ERR' AUX' OL OB OUT' DLC' RP)
        as (MCX & DIX & MFX & PRX & FLOX & HBX & SVX & SOX & OBX).
      rewrite <- EDX in MCX, DIX, MFX.
       
      rewrite (ret_pc_even SU1_RET_COMPRESS2) by (unfold SU1_RET_COMPRESS2; cbn; lia).
      apply PA_fr_lib.implM_prefix'.
      apply su1_s8.
      exact (compress1U_tail F d sv m inb A2 (b8 mod 11 - 1) rcv ZcStmtDU.ZC_TICKS out dX st' m' c9 lo1 hi1 FR' fc'
               _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
               AOK LSV RM3 KDD FRM' MCX DIX MFX ltac:(unfold ZcStmtDU.ZC_TICKS; lia) PRX FLOX DLC' HBX SVX SOX RA2 OBX OB
               ltac:(clear - OL DLR; lia) RCR ltac:(clear - B8R; pose proof (Z.mod_pos_bound b8 11 ltac:(lia)); lia)
               ltac:(clear - ILEN; unfold zlength in *; lia) RM2 LOC0).
  Qed.

  Theorem compress1_SU_A : arm_stmtSUx zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 1%N.
  Proof using CBOUND FLAG GZS_LE HPUT KEEP KEEPFILE KILL LR_FRAME LR_FRAME_S LR_TSYS LR_VM NOTE REP STAGE TW Z1S ZC.
    unfold arm_stmtSUx.
    intros F d st ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
           AOK [c MI] DI ROOM NB0 LSV SVC LOC -> -> FC FS GZR EXK.
    pose proof EXK as (_ & _ & LOC0).
    pose proof MI as (LA & LBL & V & REL & WF & CH & SCR & HP & C6B & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR
                      & SYS & SB & MEMI & ST & AUX & GZB).
    pose proof AOK as (A16 & ALO & ALS & AAB & AB47 & INB & PKC).
    pose proof ROOM as (RM1 & RM2 & RM3).
    set (SPD := ac_sp F - SU_DS_FRAME) in *.
    change (dtD_step (zlib_targetSP zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd) 1%N d) with (zstepS 1%N d).
    rewrite Z1S. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_compress.
    rewrite <- su1_entry_arm. unfold wz in *.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (ESPD : SPD + SU_DS_FRAME = ac_sp F) by (subst SPD; lia).
     
    pose proof (rw_cells_split_CB psegsUS m SPD [] 248 loc [] [128; 8; 112]%nat ltac:(exact LOC) ltac:(reflexivity)) as FS0.
    cbn [mk_CB_cells app] in FS0.
    lazymatch type of FS0 with rw_cells _ _ _ (CB 128 ?b1 :: CB 8 ?b2 :: CB 112 ?b3 :: _) =>
      set (lo1 := b1) in FS0; set (jh := b2) in FS0; set (hi1 := b3) in FS0 end.
    pose proof (rw_cells_cb_wordsSU m SPD [CB 128 lo1] 1 jh [CB 112 hi1] FS0) as LW.
    cbn [zcells zjunks app map firstn skipn] in LW.
    set (w128 := zjunk _) in LW.
    pose proof (proj1 (rw_cells_app psegsUS _ _ [CB 128 lo1] _) LW) as [FLO LW1]. cbn [cells_size csize Nat.add] in LW1.
    pose proof (proj1 (rw_cells_app psegsUS _ _ [C8 (Z_to_bv 64 w128)] _) LW1) as [FHN8 FHB]. cbn [cells_size csize Nat.add] in FHB.
    replace (SPD + Z.of_nat 128) with (SPD + 128) in FHN8, FHB by lia.
    replace (SPD + 128 + Z.of_nat 8) with (SPD + 136) in FHB by lia.
    clear FS0 LW LW1.
     
    assert (KDD : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.keep_siteOSU.KEEP_DEPTH_SU GZCLOSE_STACK_SU <= ARM_STACK_SU).
    { pose proof GZS_LE as G. unfold GzCloseS.GZCLOSE_STACK_S in G.
      assert (B1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.keep_siteOSU.KEEP_DEPTH_SU GZCLOSE_STACK_SU
                   <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.keep_siteOSU.KEEP_DEPTH_SU 20480)
        by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.keep_siteOSU.KEEP_DEPTH_SU, HPUT_DEPTH_SU; lia).
      assert (B2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.keep_siteOSU.KEEP_DEPTH_SU 20480 <= ARM_STACK_SU)
        by (apply Z.leb_le; vm_compute; reflexivity).
      lia. }
     
    unfold DslPrimD.tget. apply PA_fr_lib.implMD_pure_bind. cbn [fst snd].
     
    pose proof SCR as (TIN & TOUT & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & SCC & J1 & J2 & J3).
    pose proof (proj1 (rw_cells_app psegsUS _ _ [_] _) SCC) as [SIN SCC2]. cbn [cells_size csize Nat.add] in SCC2.
    pose proof (proj1 (rw_cells_app psegsUS _ _ [_] _) SCC2) as [SOUT _].
    replace (PDSL_STATICS + 8 + Z.of_nat 8) with (PDSL_STATICS + 16) in SOUT by lia.
    clear SCC2.
    assert (IN1L : In (p1, A1, 8208) (ac_lb F ++ LA ++ LBL)).
    { apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; clear; cbn; tauto. }
    assert (IN2L : In (p2, A2, 16400) (ac_lb F ++ LA ++ LBL)).
    { apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; clear; cbn; tauto. }
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP IN1L) as (Y1 & Y2 & Y3 & Y4 & Y5). cbn in Y1, Y2, Y3, Y4, Y5.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP IN2L) as (Z1 & Z2 & Z3 & Z4 & Z5). cbn in Z1, Z2, Z3, Z4, Z5.
    rewrite TIN, TOUT. cbn [andb negb].
     
    apply PA_fr_lib.implM_prefix'.
    eapply (su1_s0 _ (A1 + 16) (A2 + 16) m FR fc).
    - exact MEMI.
    - clear - Y1 Y2 Y3 Y4 Y5 AH. lia.
    - clear - Z1 Z2 Z3 Z4 Z5 AH. lia.
    - rewrite <- su1_page_in. unfold SU1_SB. exact SIN.
    - rewrite <- su1_page_out. unfold SU1_SB. exact SOUT.
    - intros E. exfalso. clear - E Y1 Y2 Y3 Y4 Y5. lia.
    - intros _ E. exfalso. clear - E Z1 Z2 Z3 Z4 Z5. lia.
    - intros _ _.
      apply evt_done.
      eapply implMD_bind.
      { eapply (STAGE F d st m c SPD (A1 + 16) 0%nat K_RAW FR fc).
        all: first [ exact AOK | exact MI | exact DI | (left; reflexivity) | lia
                   | exact SIN
                   | (clear - Y1 Y2 Y3 Y4 Y5 AH; lia)
                   | (unfold SPD, SU_DS_FRAME; clear - A16; lia)
                   | (unfold SPD; lia)
                   | (unfold STAGE_DEPTHP, ARM_STACK_SU in *; lia) ]. }
      cbv beta. intros inb d3 st3 ms3 PO3. unfold stageP_postSU in PO3. cbv beta iota in PO3.
      destruct PO3 as (y5 & y6 & y7 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & z28 & z29 & z30 & z31 & m4 & c4 & -> & -> & MC4 & EH4
                       & EA4 & K34 & MF34 & DI4 & ILEN & IBY & INB4 & MU4 & WM4 & PR34).
      rewrite (ret_pc_even SU1_RET_STAGE) by (unfold SU1_RET_STAGE; cbn; lia).
      change (Z.of_N (scr_cap 0)) with 8192 in ILEN, MU4.
      unfold STAGE_DEPTHP in MU4. unfold wz.
      assert (PWS4 : pws c4 = pws c) by (unfold pws; rewrite EH4; reflexivity).
       
      assert (FLO4 : rw_cells psegsUS m4 SPD [CB 128 lo1]).
      { eapply rw_cells_transport; [exact FLO| exact MU4| exact WM4|]. cbn.
        clear - Y1 Y2 Y3 Y4 Y5 AH AL ALO ALS A16. unfold SPD, SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU in *. lia. }
      assert (HN4 : rw_cells psegsUS m4 (SPD + 128) [C8 (Z_to_bv 64 w128)]).
      { eapply rw_cells_transport; [exact FHN8| exact MU4| exact WM4|]. cbn.
        clear - Y1 Y2 Y3 Y4 Y5 AH AL ALO ALS A16. unfold SPD, SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU in *. lia. }
      assert (HB4 : rw_cells psegsUS m4 (SPD + 136) [CB 112 hi1]).
      { eapply rw_cells_transport; [exact FHB| exact MU4| exact WM4|]. cbn.
        clear - Y1 Y2 Y3 Y4 Y5 AH AL ALO ALS A16. unfold SPD, SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU in *. lia. }
      assert (SV4 : rw_cells psegsUS m4 (SPD + SU_DS_SAVES_OFF) (map C8 sv)).
      { eapply rw_cells_transport; [exact SVC| exact MU4| exact WM4|]. cbn. rewrite cs_mapC8_U1, LSV.
        clear - Y1 Y2 Y3 Y4 Y5 AH AL ALO ALS A16 AAB AB47.
        unfold SPD, SU_V_OFF, SU_DS_FRAME, SU_DS_SAVES_OFF, ARM_STACK_SU, SU_TR_FRAME in *. lia. }
       
      pose proof MC4 as (LA4 & LBL4 & V4m & REL4m & WF4m & CH4m & SCR4 & HP4 & C6B4 & LR4 & AEF4 & SO4 & PAY4 & CFG4 & IB14 & IB24
                         & IB34 & ERR4 & UP4 & UR4 & SYS4 & SB4 & MEMI4 & ST4m & AUX4 & G234).
      pose proof (PA_lib.u8_pre_ofA hp F d3 st m4 c4 LA4 LBL4 AOK V4m REL4m WF4m CH4m HP4 IB14 IB24 IB34) as (WFC4 & PRE4 & PPOS4 & PTOP4).
      pose proof REL4m as (E41 & E42 & E43 & E44 & E45 & _).
      pose proof REL4m as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & EB4 & ENB4).
      set (P3 := to_bytes (d_prog d3)) in *.
      assert (PB4' : u8ro psegsUS m4 (mv_prog c4) P3) by (rewrite E41; exact PAY4).
      assert (FOK4 : dsl_flag_spec_r2.flag_ok c4).
      { pose proof (vw_bits _ WF4m) as RB. pose proof (vw_nbits _ WF4m) as RNB. unfold dsl_flag_spec_r2.flag_ok. rewrite EB4, ENB4. lia. }
      destruct (stk_split _ _ _ SPD _ ST4m ltac:(unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *; lia)) as [STlo4 SThi4].
      pose proof (PA_model.flag_sim hp (ac_pay F) (ac_cfg F) d3 c4 REL4m WF4m) as (FV & REL5 & WF5 & DK5).
      pose proof (PA_model.flagD_mf d3 (DinvKeepD.dinv_pc d3 DI4)) as MF5. pose proof (PA_model.flagD_dinv d3 DI4) as DI5.
      eapply (PA_lib.implMD_run_bind _ PA_model.flagD); [intros st0; apply PA_model.dsl_flag_run|].
      set (wb := fst (PA_model.flagD d3)) in *. set (d5 := snd (PA_model.flagD d3)) in *.
      apply PA_fr_lib.implM_prefix'.
      apply su1_s1.
      eapply (CBOUND _ (zlength inb) m4 FR fc).
      { unfold zlength in *. lia. }
      intros y11 y12 y13.
      rewrite (ret_pc_even SU1_RET_CBOUND) by (unfold SU1_RET_CBOUND; cbn; lia).
      apply su1_s2.
      eapply evt_cut.
      { eapply (FLAG SPD (ac_sp F + SU_V_OFF) c4 P3 (ac_lo F) m4 FR fc);
          [exact V4m| exact PB4'| exact MEMI4| exact PRE4| exact FOK4| exact STlo4| unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *; lia
          | unfold SPD, SU_DS_FRAME, SU_V_OFF, ARM_STACK_SU in *; lia
          | clear - E41 E42 PTOP4 ALO; unfold zlength in *; lia]. }
      cbv beta. intros ms5 (y51 & y511 & y512 & y513 & m5 & -> & MU5 & WM5 & MI5 & V5 & PB5 & STlo5).
      rewrite (ret_pc_even SU1_RET_FLAGA) by (unfold SU1_RET_FLAGA; cbn; lia).
      rewrite <- FV.
      set (c5 := dsl_flag_spec_r2.flag_vmc c4 P3) in *.
      assert (ST5 : stk psegsUS m5 (ac_lo F) (ac_sp F))
        by (eapply stk_merge; [exact STlo5| eapply stk_transport_disjoint; [exact SThi4| exact MU5| exact WM5| cbn; unfold SPD, SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU in *; lia]
            | unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *; lia]).
      assert (DST5 : d_steps d5 = d_steps d3)
        by exact (af_steps _ _ (mf_arm_frame 0 d3 d5 MF5 ltac:(first [ (unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia) | (vm_compute; discriminate) ]))).
      pose proof DK5 as (KP & KC & KFE & KH & KT & KA & KB & KS & KN & KOB & KOW & KDG & KTE).
      assert (MC5 : MemInvSUc librep hp F d5 st m5 c5).
      { eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d3 d5 st m4 m5 _ c4 c5 AOK MC4 MU5 WM5);
          try first [exact MI5| exact ST5| exact V5| exact REL5| exact WF5| exact KA| exact KH| exact KT| exact KB| exact KP| exact KC
                    | exact KS| exact KN| exact DST5| exact (Z.eq_le_incl _ _ (eq_sym DST5))
                    | (subst c5; unfold dsl_flag_spec_r2.flag_vmc; vmcbn; reflexivity)].
        unfold PA_fr_lib.wbelow.
        apply Forall_cons; [cbn [fst snd]; unfold SPD, SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU in *; lia|].
        apply Forall_cons; [cbn [fst snd]; unfold SPD, SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU in *; lia|].
        apply Forall_cons; [cbn [fst snd]; unfold SPD, SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU in *; lia|].
        apply Forall_nil. }
      assert (BDR : 0 <= Deflate.compressBound_m (zlength inb) < 2^64).
      { unfold Deflate.compressBound_m. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.ZIface.wrap64_range. }
       
      assert (FLO5 : rw_cells psegsUS m5 SPD [CB 128 lo1]).
      { eapply rw_cells_transport; [exact FLO4| exact MU5| exact WM5|]. cbn. unfold SPD, SU_V_OFF, SU_DS_FRAME in *. lia. }
      assert (HN5 : rw_cells psegsUS m5 (SPD + 128) [C8 (Z_to_bv 64 w128)]).
      { eapply rw_cells_transport; [exact HN4| exact MU5| exact WM5|]. cbn. unfold SPD, SU_V_OFF, SU_DS_FRAME in *. lia. }
      assert (HB5 : rw_cells psegsUS m5 (SPD + 136) [CB 112 hi1]).
      { eapply rw_cells_transport; [exact HB4| exact MU5| exact WM5|]. cbn. unfold SPD, SU_V_OFF, SU_DS_FRAME in *. lia. }
      assert (SV5 : rw_cells psegsUS m5 (SPD + SU_DS_SAVES_OFF) (map C8 sv)).
      { eapply rw_cells_transport; [exact SV4| exact MU5| exact WM5|]. cbn. rewrite cs_mapC8_U1, LSV.
        unfold SPD, SU_V_OFF, SU_DS_FRAME, SU_DS_SAVES_OFF in *. lia. }
      assert (SIN5 : rw_cells psegsUS m5 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16))]).
      { eapply rw_cells_transport; [eapply rw_cells_transport; [exact SIN| exact MU4| exact WM4|]| exact MU5| exact WM5|].
        all: cbn; clear - Y1 Y2 Y3 Y4 Y5 AH AL ALO ALS A16; unfold PDSL_STATICS, SU_V_OFF, SPD, SU_DS_FRAME, ARM_STACK_SU in *.
        all: lia. }
      assert (SOUT5 : rw_cells psegsUS m5 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]).
      { eapply rw_cells_transport; [eapply rw_cells_transport; [exact SOUT| exact MU4| exact WM4|]| exact MU5| exact WM5|].
        all: cbn; clear - Y1 Y2 Y3 Y4 Y5 Z1 Z2 Z3 Z4 Z5 AH AL ALO ALS A16; unfold PDSL_STATICS, SU_V_OFF, SPD, SU_DS_FRAME, ARM_STACK_SU in *.
        all: lia. }
      assert (INB5 : bytes_at psegsUS m5 (A1 + 16) (to_bytes inb)).
      { eapply bytes_at_transport; [exact INB4| exact MU5|].
        rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.ModelInv.length_to_bytes. cbn.
        clear - Y1 Y2 Y3 Y4 Y5 AH AL ALO ALS A16 ILEN. unfold zlength in *. unfold SU_V_OFF, SPD, SU_DS_FRAME, ARM_STACK_SU in *. lia. }
      assert (PRA5 : presSU F (winArmSU F) m m5).
      { eapply PA_fr_lib.presSU_trans; [eapply presS_monoU1; [intros q X; left; exact X| exact PR34]|].
        eapply (PA_minv.presSU_arm F st LA4 LBL4 m4 m5 _ []); [exact HP4| exact AOK| exact MU5| exact WM5| | intros iv []].
        apply PA_minv.wpres_cons_V; [unfold SU_V_OFF in *; lia| unfold SU_V_OFF in *; lia|].
        apply PA_minv.wpres_cons_V; [unfold SU_V_OFF in *; lia| unfold SU_V_OFF in *; lia|].
        apply PA_minv.wpres_cons_stk; [unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *; lia| unfold SPD, SU_DS_FRAME, SU_DS_SAVES_OFF, ARM_STACK_SU in *; lia|].
        apply PA_minv.wpres_nil. }
      assert (MF05 : mf 0 d d5) by exact (mf_trans 0 0 d d3 d5 MF34 MF5 ltac:(lia) ltac:(lia)).
       
      eapply (su1_s3 _ (Z.b2z wb) (Deflate.compressBound_m (zlength inb)) m5 FR fc).
      { destruct wb; cbn; lia. }
      { exact BDR. }
      +  
        intros FL0. assert (EWB : wb = false) by (destruct wb; [cbn in FL0; lia| reflexivity]).
        pose proof MC5 as (LA5 & LBL5 & V5m & REL5m & WF5m & CH5m & SCR5 & HP5 & C6B5 & LR5 & AEF5 & SO5 & PAY5 & CFG5 & IB15 & IB25
                           & IB35 & ERR5 & UP5 & UR5 & SYS5 & SB5 & MEMI5 & ST5m & AUX5 & GZB5).
        pose proof (PA_lib.u8_pre_ofA hp F d5 st m5 c5 LA5 LBL5 AOK V5m REL5m WF5m CH5m HP5 IB15 IB25 IB35) as (WFC5 & PRE5 & PPOS5 & PTOP5).
        pose proof REL5m as (G1 & G2 & G3 & G4 & G5 & Grest).
        pose proof PRE5 as (_ & _ & _ & _ & PL5 & PCFE5 & FEPL5 & _ & _).
        assert (PLO5 : mv_prog c5 + mv_prog_len c5 <= ac_lo F).
        { rewrite <- PL5, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.ModelInv.length_to_bytes, G1. clear - PTOP5 ALO. unfold zlength in PTOP5. lia. }
        destruct (stk_split psegsUS m5 (ac_lo F) SPD (ac_sp F) ST5m ltac:(unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *; lia)) as [STL5 STH5].
        eapply evt_cut; [eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.U_u16_SU_proof.U_dsl_bounded_SU_proof
                                   SPD (ac_sp F + SU_V_OFF) c5 (to_bytes (d_prog d5)) 16384 (ac_lo F) m5);
                         [ exact V5m| rewrite G1; unfold u8ro; exact PAY5| exact MEMI5| exact PRE5| lia| exact STL5
                         | unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *; lia| unfold SPD, SU_V_OFF, SU_DS_FRAME in *; lia| exact PLO5]|].
        cbv beta. intros ms6 (z1 & w11 & w12 & w13 & w14 & w15 & m6 & -> & MU6 & WM6 & MI6 & V6 & PB6 & STL6).
        rewrite (ret_pc_even SU1_RET_BOUNDED) by (unfold SU1_RET_BOUNDED; cbn; lia).
        set (P5 := to_bytes (d_prog d5)) in *.
        set (u16p := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_u16.u16_pc c5 P5) in *.
        set (bnd := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_bounded.bounded_val c5 P5 16384) in *.
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.A26_sim.bounded_sim hp (ac_pay F) (ac_cfg F) SC_OUT d5 c5 REL5m WF5m)
          as (OCV & RELb & WFb & Kb).
        change (Z.of_N SC_OUT) with 16384 in OCV. fold P5 in OCV, RELb. fold u16p in RELb. fold bnd in OCV.
        set (d6 := snd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD.A26D.boundedD SC_OUT d5)) in *.
        pose proof Kb as (KbP & KbC & KbF & KbH & KbT & KbA & KbB & KbS & KbN & KbO & KbW & KbD & KbTE).
        assert (ST6 : stk psegsUS m6 (ac_lo F) (ac_sp F)).
        { eapply (stk_merge psegsUS m6 _ SPD); [exact STL6| | unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *; lia].
          eapply stk_transport_disjoint; [exact STH5| exact MU6| exact WM6|]. cbn. unfold SPD, SU_V_OFF, SU_DS_FRAME in *. lia. }
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.A26_model.boundedD_prstep SC_OUT d5) as PS56. fold d6 in PS56.
        pose proof (prstep_stepsU1 _ _ PS56) as SS6.
        assert (MC6 : MemInvSUc librep hp F d6 st m6 (set_pc c5 u16p)).
        { eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d5 d6 st m5 m6
                    [(ac_sp F + SU_V_OFF + 16, ac_sp F + SU_V_OFF + 24); (SPD - 32, SPD)] c5 (set_pc c5 u16p));
            first [ exact AOK | exact MC5 | exact MU6 | exact WM6 | exact MI6 | exact ST6 | exact V6 | exact RELb | exact WFb | exact SS6
                  | (rewrite SS6; apply Z.le_refl)
                  | (destruct c5; reflexivity)
                  | assumption
                  | (repeat constructor; cbn; unfold SPD, SU_V_OFF, ARM_STACK_SU, SU_DS_FRAME in *; lia) ]. }
        pose proof (DinvKeepD.dinv_pc d5 DI5) as PC5.
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.prstep_mf _ _ PS56 PC5) as MF56.
        pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.prstep_dinv _ _ PS56 PC5 DI5) as DI6.
        assert (BNDR : 0 <= bnd <= 16384).
        { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_bounded.bounded_val_range c5 P5 16384 ltac:(lia) PCFE5) as (B1 & B2 & B3).
          fold bnd in B1. lia. }
         
        apply evt_done. rewrite EWB. cbv beta iota.
        lazymatch goal with |- implM _ _ _ _ ?ms0 =>
          eapply implMD_bind with (Q1 := fun p s' ms' => p = (bnd, d6) /\ s' = st /\ ms' = ms0) end.
        { eapply (PA_lib.implMD_run_bind _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD.A26D.boundedD SC_OUT));
            [intros st0; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD.A26D.dsl_bounded_run|].
          cbv beta. apply implMD_ret. apply evt_done. fold d6. rewrite OCV. auto. }
        intros a' d' s' ms' (E & -> & ->). inversion E; subst a' d'. clear E.
         
        apply PA_fr_lib.implM_prefix'. apply su1_s4. apply evt_done.
        assert (FLO6 : rw_cells psegsUS m6 SPD [CB 128 lo1]).
        { eapply rw_cells_transport; [exact FLO5| exact MU6| exact WM6|]. cbn. unfold SPD, SU_V_OFF, SU_DS_FRAME in *. lia. }
        assert (HN6 : rw_cells psegsUS m6 (SPD + 128) [C8 (Z_to_bv 64 w128)]).
        { eapply rw_cells_transport; [exact HN5| exact MU6| exact WM6|]. cbn. unfold SPD, SU_V_OFF, SU_DS_FRAME in *. lia. }
        assert (HB6 : rw_cells psegsUS m6 (SPD + 136) [CB 112 hi1]).
        { eapply rw_cells_transport; [exact HB5| exact MU6| exact WM6|]. cbn. unfold SPD, SU_V_OFF, SU_DS_FRAME in *. lia. }
        assert (SV6 : rw_cells psegsUS m6 (SPD + SU_DS_SAVES_OFF) (map C8 sv)).
        { eapply rw_cells_transport; [exact SV5| exact MU6| exact WM6|]. cbn. rewrite cs_mapC8_U1, LSV.
          unfold SPD, SU_V_OFF, SU_DS_FRAME, SU_DS_SAVES_OFF in *. lia. }
        assert (SIN6 : rw_cells psegsUS m6 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16))]).
        { eapply rw_cells_transport; [exact SIN5| exact MU6| exact WM6|].
          cbn; clear - AH AL ALO ALS A16; unfold PDSL_STATICS, SU_V_OFF, SPD, SU_DS_FRAME, ARM_STACK_SU in *. lia. }
        assert (SOUT6 : rw_cells psegsUS m6 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]).
        { eapply rw_cells_transport; [exact SOUT5| exact MU6| exact WM6|].
          cbn; clear - AH AL ALO ALS A16; unfold PDSL_STATICS, SU_V_OFF, SPD, SU_DS_FRAME, ARM_STACK_SU in *. lia. }
        assert (INB6 : bytes_at psegsUS m6 (A1 + 16) (to_bytes inb)).
        { eapply bytes_at_transport; [exact INB5| exact MU6|].
          rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.ModelInv.length_to_bytes. cbn.
          clear - Y1 Y2 Y3 Y4 Y5 AH AL ALO ALS A16 ILEN. unfold zlength in *. unfold SU_V_OFF, SPD, SU_DS_FRAME, ARM_STACK_SU in *. lia. }
        assert (PRA6 : presSU F (winArmSU F) m m6).
        { eapply PA_fr_lib.presSU_trans; [exact PRA5|].
          eapply (PA_minv.presSU_arm F st LA5 LBL5 m5 m6 _ []); [exact HP5| exact AOK| exact MU6| exact WM6| | intros iv []].
          apply PA_minv.wpres_cons_V; [unfold SU_V_OFF in *; lia| unfold SU_V_OFF in *; lia|].
          apply PA_minv.wpres_cons_stk; [unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *; lia| unfold SPD, SU_DS_FRAME, SU_DS_SAVES_OFF, ARM_STACK_SU in *; lia|].
          apply PA_minv.wpres_nil. }
        assert (MF06 : mf 0 d d6) by exact (mf_trans 0 0 d d5 d6 MF05 MF56 ltac:(lia) ltac:(lia)).
        eapply (compress1U_mid F d st sv m inb A1 A2 bnd d6 m6 (set_pc c5 u16p) (Z_to_bv 64 w128) lo1 hi1 FR fc);
          first [ exact AOK | exact LSV | exact RM2 | exact RM3 | exact KDD | exact FC | exact MC6 | exact DI6 | exact MF06 | exact PRA6
                | exact FLO6 | exact HN6 | exact HB6 | exact SV6 | exact SIN6 | exact SOUT6 | exact INB6 | exact IBY
                | exact ILEN | exact BNDR | exact LOC0 | lia
                | (clear - Y1 Y2 Y3 Y4 Y5 AH; lia) | (clear - Z1 Z2 Z3 Z4 Z5 AH; lia) ].
      +  
        intros FL1. assert (EWB : wb = true) by (destruct wb; [reflexivity| cbn in FL1; lia]).
        apply evt_done. rewrite EWB. cbv beta iota.
        apply implMD_ret_bindU1.
        replace (if Z.of_N SC_OUT <? Deflate.compressBound_m (zlength inb) then Z.of_N SC_OUT else Deflate.compressBound_m (zlength inb))
          with (Z.min (Deflate.compressBound_m (zlength inb)) 16384)
          by (change (Z.of_N SC_OUT) with 16384; destruct (Z.ltb_spec 16384 (Deflate.compressBound_m (zlength inb))); lia).
        eapply (compress1U_mid F d st sv m inb A1 A2 _ d5 m5 c5 (Z_to_bv 64 w128) lo1 hi1 FR fc);
          first [ exact AOK | exact LSV | exact RM2 | exact RM3 | exact KDD | exact FC | exact MC5 | exact DI5 | exact MF05 | exact PRA5
                | exact FLO5 | exact HN5 | exact HB5 | exact SV5 | exact SIN5 | exact SOUT5 | exact INB5 | exact IBY
                | exact ILEN | exact LOC0 | lia
                | (clear - Y1 Y2 Y3 Y4 Y5 AH; lia) | (clear - Z1 Z2 Z3 Z4 Z5 AH; lia)
                | (split; [apply Z.min_glb; lia| apply Z.le_min_r]) ].
  Qed.

  Theorem SU_A01_proof : SU_A01.SU_A01_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof using BK1S BKK1S CBOUND FLAG GZS_LE HPUT KEEP KEEPFILE KILL LR_FRAME LR_FRAME_S LR_TSYS LR_VM NOTE REP STAGE TW Z1S ZC.
    exact (SU_A01_of_core compress1_SU_A).
  Qed.
End Arm1SU.
