(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Inflate InflateHead GzHeader.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD ZArmsGen BudLift BlkLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzLocaleP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require LocalePresSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCloseS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import kill_stmtSU hput_siteSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import stage_consts_r2 stage_sitePSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require PA_fr_lib PA_lib PA_model U_u8 H_u16 H_bounded A26_sim A26_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require U_u16_SU_proof.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_A15_lib.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DP.Tr2.Sites Require LibRepDef_r2.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require minvc_reframe_hSU_proof keep_siteOSU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_A20_walk.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_A20.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require ModelInv.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require SpinePure.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require RihLinesS DinvKeepD.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Sp Require A_ipushL A_notecntL.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require LibRepCurInf_r2 LibRepMsg_r2 LibRepRih_r2.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import LibRepCurDef_r2.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require report_ihdr_siteSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import want_inf_site_stmtOSU inflate_sitePSU keep_cur_infOSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import report_siteGPSU note_siteGSU note_counters_siteASU note_msg_siteOSU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).
 
Lemma S10_ENTRY_arm : SU_IP_ENTRY = SU_ARM_ENTRY 20.
Proof. vm_compute. reflexivity. Qed.
Lemma S10_EXIT_depi : SU_IP_EXIT = SU_DEPI.
Proof. vm_compute. reflexivity. Qed.
 
Lemma cs_mapC8_10 : forall l : list word, cells_size (map C8 l) = (8 * length l)%nat.
Proof. induction l as [|x l IH]; cbn [map cells_size csize]; [reflexivity|]. rewrite IH. cbn [length]. lia. Qed.
 
Lemma rw_cells_presS_keep10 : forall {rc : runConstT} F (Wn : Z -> Prop) m m' A cs,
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
 
Lemma presS_store10 : forall {rc : runConstT} F st (L : list block) m m' (W : Z -> Prop) l h,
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
 
Lemma presS_store10g : forall {rc : runConstT} F st (L : list block) m0 m m' (W : Z -> Prop) l h,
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
 
Lemma presS_mono10 : forall {rc : runConstT} F (W W' : Z -> Prop) m m', (forall a, W a -> W' a) -> presSU F W m m' -> presSU F W' m m'.
Proof.
  intros rc F W W' m m' HW P a Ha HC. apply P; [exact Ha|].
  destruct HC as [[H1 H2]|HC]; [left; split; [exact H1| intros X; apply H2; apply HW; exact X]| right; exact HC].
Qed.
 
Lemma vat_cells10 : forall m vA v, VAT psegsUS m vA v ->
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
 
Lemma vat_set_pcS10 : forall m m' vA v x, VAT psegsUS m vA v -> munch [(vA + 16, vA + 24)] m m' -> wmono psegsUS m m' ->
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
 
Lemma rw_cells_C8_eqS10 : forall m A (x y : word), rw_cells psegsUS m A [C8 x] -> rw_cells psegsUS m A [C8 y] -> x = y.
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
Lemma rw_cells_C8_lit_eqS10 : forall m A x y, rw_cells psegsUS m A [C8 (Z_to_bv 64 x)] -> rw_cells psegsUS m A [C8 (Z_to_bv 64 y)] ->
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
 
 
Definition push_lineS10 (wb flush inn cap rcx left : Z) : list Z :=
  s"inf_push wb=" ++ sdecZ wb ++ s" flush=" ++ sdecZ flush ++ s" in=" ++ udecZ inn ++ s" cap=" ++ udecZ cap
  ++ s" rc=" ++ sdecZ rcx ++ s" left=" ++ udecZ left ++ nl.
Lemma push_lineS10_len : forall wb flush inn cap rcx left, 1 <= zlength (push_lineS10 wb flush inn cap rcx left) <= 239.
Proof.
  intros. unfold push_lineS10, zlength, nl. cbv delta [DslBytes.byte].
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.sdecZ_length wb) as L1. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.sdecZ_length flush) as L2.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.udecZ_length inn) as L3. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.udecZ_length cap) as L4.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.sdecZ_length rcx) as L5. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.udecZ_length left) as L6.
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
 
Lemma vnote_d_S_out_bytesS10 : forall l (d : DS), d_out_bytes (vnote_d_SU true l d) = d_out_bytes d + zlength l.
Proof. intros l d. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d. destruct (d_terse d); [| match goal with |- context [if ?b then _ else _] => destruct b end]; reflexivity. Qed.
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
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.udecZ_length a) as L1. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.udecZ_length b) as L2.
  pose proof (hex8_lenS10 c) as L3. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.sdecZ_length e) as L4.
  cbv delta [DslBytes.byte] in L1, L2, L3, L4.
  generalize dependent (udecZ a). generalize dependent (udecZ b).
  generalize dependent (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.hex8 c). generalize dependent (sdecZ e). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma nm_linePS_lenS10 : forall z, zlength (nm_linePSU z) <= 239.
Proof.
  intros z. unfold nm_linePSU. destruct (zs_msg z =? MSG_NULL).
  - unfold zlength. cbn. lia.
  - unfold zlength. rewrite firstn_length.
    match goal with |- context [Nat.min 239 ?k] => generalize (Nat.le_min_l 239 k); generalize (Nat.min 239 k) end.
    intros n Hn. lia.
Qed.
Lemma vnote_ob_stepS10 : forall l (D : DS), zlength l <= 239 -> d_out_bytes (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d true l D) <= d_out_bytes D + 239.
Proof.
  intros l D HL. assert (E : d_out_bytes (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d true l D) = d_out_bytes D + zlength l)
    by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d; destruct (d_terse D); [| match goal with |- context [if ?b then _ else _] => destruct b end]; reflexivity).
  rewrite E. lia.
Qed.
Lemma cnt_lineS10_bytes : forall a b c e, Forall (fun ch => 0 <= ch < 256) (cnt_lineS10 a b c e).
Proof.
  intros. unfold cnt_lineS10, nl.
  repeat first [apply hex8_bytesS10| apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app
               | apply bytes_ok_cons; [lia|]].
Qed.
 
Lemma implMD_modify_bindS10 : forall {B} (f : DS -> DS) (k : unit -> MD PState bptr DslZlibS.zt DslZlibS.zobj B) (d : DS) st Q ms,
  implM psegsUS (k tt (f d)) st Q ms -> implM psegsUS (bindD (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.modify f) k d) st Q ms.
Proof.
  intros B f k d st Q ms H0. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.modify.
  eapply implMD_bind with (Q1 := fun p s' ms' => p = (tt, f d) /\ s' = st /\ ms' = ms).
  - apply implMD_modify. apply evt_done. auto.
  - intros [] d' s' ms' (E & -> & ->). inversion E; subst. exact H0.
Qed.
 
Lemma implMD_hd_getS10 : forall {B} (id : Z) (k : GzHeader.gz_header -> MD PState bptr DslZlibS.zt DslZlibS.zobj B) (d : DS) st Q ms,
  implM psegsUS (k (hd_lookup (zt_heads (d_t d)) id) d) st Q ms ->
  implM psegsUS (bindD (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.hd_get id) k d) st Q ms.
Proof.
  intros B id k d st Q ms H. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.hd_get.
  eapply implMD_bind with (Q1 := fun r s' ms' => r = (hd_lookup (zt_heads (d_t d)) id, d) /\ s' = st /\ ms' = ms).
  - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.tget. apply PA_fr_lib.implMD_pure_bind. cbn [fst snd].
    apply implMD_ret. apply evt_done. auto.
  - intros a d' s' ms' (E & -> & ->). injection E as -> ->. exact H.
Qed.
 
 
Lemma inf_flushes_mod5S20 : forall b, 0 <= b < 256 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.inf_flushes (Z.to_N b mod 5) = su20_flush (b mod 5).
Proof.
  intros b Hb. assert (R : (0 <= b mod 5 < 5)) by (apply Z.mod_pos_bound; lia).
  replace (Z.to_N b mod 5)%N with (Z.to_N (b mod 5)) by (rewrite Z2N.inj_mod by lia; reflexivity).
  assert (C : b mod 5 = 0 \/ b mod 5 = 1 \/ b mod 5 = 2 \/ b mod 5 = 3 \/ b mod 5 = 4) by lia.
  destruct C as [E | [E | [E | [E | E]]]]; rewrite E; reflexivity.
Qed.
 
Lemma su20_flush_range : forall b, 0 <= b < 256 -> Z_NO_FLUSH <= su20_flush (b mod 5) <= Z_TREES.
Proof.
  intros b Hb. assert (C : b mod 5 = 0 \/ b mod 5 = 1 \/ b mod 5 = 2 \/ b mod 5 = 3 \/ b mod 5 = 4)
    by (pose proof (Z.mod_pos_bound b 5 ltac:(lia)); lia).
  destruct C as [E | [E | [E | [E | E]]]]; rewrite E; vm_compute; split; discriminate.
Qed.


Lemma dinv_hookU20 : forall (d : DS) bl n, dinv d -> ids_ok bl n -> d_alloc_n d <= n < 2^31 -> dinv (sd_alloc_n (sd_blocks d bl) n).
Proof.
  intros d bl n [W L A H0 HB HI] IO R. pose proof (vw_alloc_n _ W) as AN.
  constructor; cbn; try assumption.
  destruct W; constructor; cbn; try assumption; lia.
Qed.
Lemma mf_hookU20 : forall k (d : DS) bl n, 0 <= k -> d_pc d <= d_fe d -> d_alloc_n d <= n <= d_alloc_n d + k ->
  mf k d (sd_alloc_n (sd_blocks d bl) n).
Proof. intros k d bl n Hk Hpc Hn. constructor; cbn; try reflexivity; try lia; exists []; reflexivity. Qed.
Lemma nodup_app_introU20 : forall {A} (l1 l2 : list A), List.NoDup l1 -> List.NoDup l2 -> (forall x, In x l1 -> ~ In x l2) -> List.NoDup (l1 ++ l2).
Proof.
  intros A l1. induction l1 as [|x l1 IH]; intros l2 N1 N2 D; cbn; [exact N2|]. inversion N1 as [|x' l' NI N1']; subst. constructor.
  - intros H. apply in_app_or in H. destruct H as [H|H]; [exact (NI H)| exact (D x (or_introl eq_refl) H)].
  - apply IH; [exact N1'| exact N2| intros y Hy; apply D; right; exact Hy].
Qed.
Lemma ids_ok_grantU20 : forall (nb bl : list (N * (bptr * Z))) n0 n, ids_ok bl n0 -> n0 <= n ->
  (forall b, In b (map fst nb) -> n0 <= Z.of_N b < n) -> List.NoDup (map fst nb) -> ids_ok (nb ++ bl) n.
Proof.
  intros nb bl n0 n [FA ND] Hn HB NDb. split.
  - apply Forall_app. split.
    + apply Forall_forall. intros x Hx. pose proof (HB (fst x) (in_map fst nb x Hx)). lia.
    + eapply Forall_impl; [| exact FA]. cbn. intros x Hx. lia.
  - rewrite map_app. apply nodup_app_introU20; [exact NDb| exact ND|].
    intros x Hx Hy. pose proof (HB x Hx) as B1. apply in_map_iff in Hy. destruct Hy as (y & <- & Hy).
    rewrite Forall_forall in FA. pose proof (FA y Hy). lia.
Qed.
Lemma dinv_sd_tU20 : forall (d : DS) t, dinv d -> dinv (sd_t d t).
Proof. intros d t [W L A H00 HBY HID]. destruct W; constructor; [constructor| | | | |]; cbn; assumption. Qed.
Lemma mf_sd_tU20 : forall k (d0 d : DS) t, mf k d0 d -> mf 0 d (sd_t d t).
Proof.
  intros k d0 d t F. pose proof (mf_pc _ _ _ F). pose proof (mf_fe _ _ _ F).
  destruct d; constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity.
Qed.
 
Lemma mf_reflU20 : forall k (d0 d : DS), mf k d0 d -> mf 0 d d.
Proof.
  intros k d0 d F. pose proof (mf_pc _ _ _ F). pose proof (mf_fe _ _ _ F).
  destruct d; constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity.
Qed.
Lemma set_pc_set_pcS10 : forall (v : vmc) a b, set_pc (set_pc v a) b = set_pc v b.
Proof. intros [] a b. reflexivity. Qed.
 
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


Lemma presS_store2_10 : forall {rc : runConstT} F st (L : list block) m0 m m' (W : Z -> Prop) l h l2 h2,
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
 
Lemma prstep_steps10 : forall (d1 d2 : DS), OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.prstep d1 d2 -> d_steps d2 = d_steps d1.
Proof. intros d1 d2 (p & r & -> & _). destruct d1; reflexivity. Qed.
 
Lemma wbSU_WB_OF10 : forall h, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg.SU_A15_walk.wbSU h = WB_OF h.
Proof. intros h. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg.SU_A15_walk.wbSU, WB_OF, WB_BIAS. reflexivity. Qed.


Lemma rih_note_lenU20 : forall g, zlength (RihLinesS.rih_note_line g) <= 239.
Proof.
  intros g. unfold RihLinesS.rih_note_line, zlength, nl. cbv delta [DslBytes.byte].
  repeat match goal with
    | |- context [sdecZ ?x] => let L := fresh "L" in pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.sdecZ_length x) as L;
                               cbv delta [DslBytes.byte] in L; generalize dependent (sdecZ x); intros
    | |- context [udecZ ?x] => let L := fresh "L" in pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.udecZ_length x) as L;
                               cbv delta [DslBytes.byte] in L; generalize dependent (udecZ x); intros
  end.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma rih_opt_okU20 : forall w o, Forall (fun l => zlength l <= 239) (RihLinesS.rih_opt w o) /\ (length (RihLinesS.rih_opt w o) <= 1)%nat.
Proof.
  intros w o. unfold RihLinesS.rih_opt. destruct o as [bs|]; [| split; [constructor| cbn; lia]].
  split; [| cbn; lia]. constructor; [| constructor]. unfold zlength. rewrite firstn_length.
  match goal with |- context [Nat.min 239 ?x] => pose proof (Nat.le_min_l 239 x) as Y end. lia.
Qed.
Lemma rih_lines_okU20 : forall t, Forall (fun l => zlength l <= 239) (RihLinesS.rih_lines t) /\ (length (RihLinesS.rih_lines t) <= 4)%nat.
Proof.
  intros t. unfold RihLinesS.rih_lines. destruct (zt_ihdr t =? 0); [split; [constructor| cbn; lia]|].
  cbv zeta.
  match goal with |- context [RihLinesS.rih_opt _ ?a ++ RihLinesS.rih_opt _ ?b ++ RihLinesS.rih_opt _ ?e] =>
    destruct (rih_opt_okU20 (s"  hdr_extra") a) as [F1 N1]; destruct (rih_opt_okU20 (s"  hdr_name") b) as [F2 N2];
    destruct (rih_opt_okU20 (s"  hdr_comm") e) as [F3 N3] end.
  split.
  - apply Forall_app. split; [constructor; [apply rih_note_lenU20| constructor]|].
    apply Forall_app. split; [exact F1|]. apply Forall_app. split; [exact F2| exact F3].
  - rewrite !length_app. cbn [length]. lia.
Qed.
Lemma vnotes_hU20 : forall ls (d : DS), d_h (report_ihdr_siteSU.vnotes_d_SU ls d) = d_h d.
Proof.
  unfold report_ihdr_siteSU.vnotes_d_SU. induction ls as [|l ls IH]; intros d; [reflexivity|].
  cbn [fold_left]. rewrite IH. exact (proj1 (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d_same true l d))).
Qed.
Lemma vnotes_dinvU20 : forall ls (d : DS), Forall (fun l => zlength l <= 239) ls ->
  d_out_bytes d + 239 * Z.of_nat (length ls) < 2^63 -> dinv d -> dinv (report_ihdr_siteSU.vnotes_d_SU ls d).
Proof.
  unfold report_ihdr_siteSU.vnotes_d_SU. induction ls as [|l ls IH]; intros d FA OB DI; [exact DI|].
  cbn [fold_left length] in *. inversion FA as [|? ? Hl FA']; subst.
  pose proof (DinvKeepD.dinv_pc d DI) as PC.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d_mf true l d Hl PC) as M1. pose proof (mf_out_bytes _ _ _ M1) as OB1.
  apply IH; [exact FA'| lia| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d_dinv; [exact Hl| lia| exact DI]].
Qed.
 
Lemma vnotes_mfU20 : forall ls (d : DS), Forall (fun l => zlength l <= 239) ls -> d_pc d <= d_fe d ->
  mf (Z.of_nat (length ls)) d (report_ihdr_siteSU.vnotes_d_SU ls d).
Proof.
  unfold report_ihdr_siteSU.vnotes_d_SU. induction ls as [|l ls IH]; intros d FA PC.
  - cbn. apply mf_refl; [lia| exact PC].
  - cbn [fold_left length]. inversion FA as [|? ? Hl FA']; subst.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d_mf true l d Hl PC) as M1.
    assert (PC1 : d_pc (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d true l d) <= d_fe (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d true l d))
      by (pose proof (mf_pc _ _ _ M1); pose proof (mf_fe _ _ _ M1); lia).
    pose proof (IH _ FA' PC1) as M2.
    replace (Z.of_nat (S (length ls))) with (1 + Z.of_nat (length ls)) by lia.
    eapply mf_trans; [exact M1| exact M2| lia| lia].
Qed.
 
Lemma vnote_vmc_f_hU20 : forall fold lineb v n e,
  mv_h (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.P_vnote.vnote_vmc_f fold lineb v n e) = mv_h v.
Proof. intros. reflexivity. Qed.
Lemma vnotes_vmc_hU20 : forall ls c, mv_h (report_ihdr_siteSU.vnotes_vmc_SU ls c) = mv_h c.
Proof.
  unfold report_ihdr_siteSU.vnotes_vmc_SU. induction ls as [|l ls IH]; intros c; [reflexivity|].
  cbn [fold_left]. rewrite IH. reflexivity.
Qed.
Section Arm20SU.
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
  Variable srep_inf : mem -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trep : mem -> DslZlibS.zt -> list block -> (Z -> option Z) -> Prop.
  Variable tfp : DslZlibS.zt -> list block -> (Z -> option Z) -> Z -> Prop.
  Variable hfp : DslZlibS.zt -> list block -> (Z -> option Z) -> Z -> Z -> Prop.
  Variable GZCLOSE_STACK_SU : Z.    
  #[local] Abbreviation KD := (ZArmsD.zkillD_def raw_malloc raw_free).
  #[local] Abbreviation KI := (ZArmsD.zkillD_inf raw_malloc raw_free).
  #[local] Abbreviation KG := (ZArmsD.zkillD_gz raw_malloc raw_free).
   
  Hypothesis LR_FRAME : LR_FRAME_lawSU librep.
  Hypothesis LR_VM : LR_VM_lawSU librep.
  Hypothesis LR_ZSTRM : LR_ZSTRM_lawSU librep.
   
  Hypothesis LR_HP_NZ : LR_HP_NZ_lawSU hp.
  Hypothesis LR_FA_READY : LR_FA_READY_lawSU librep.
   
  Hypothesis LR_SLOT_INF : LR_SLOT_INF_lawSU librep srep_inf trep tfp hfp.
  Hypothesis LR_BLKS : LR_BLKS_lawSU librep.
  Hypothesis LR_ZTINV : LR_ZTINV_lawSU librep.
  Hypothesis LR_HP_SOME : LR_HP_SOME_lawSU hp.
   
  Hypothesis LR_INF_MSG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.LibRepMsg_r2.LR_INF_MSG_stmt librep.
  Hypothesis LR_RIH : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.LibRepRih_r2.LR_RIH_stmt librep.
  Hypothesis CUR_CELLS : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.LibRepCurInf_r2.LibRepCur_inf4_cells_r2_stmt librep hp.
  Hypothesis CUR_FRAME : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.LibRepCurInf_r2.LibRepCur_inf4_frame_r2_stmt librep hp.
  Hypothesis CUR_CNT : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.LibRepCurInf_r2.LibRepCur_inf_cnt_r2_stmt librep hp.
   
  Hypothesis TW : towrite_stmt.
   
  Hypothesis KILL : KILL_SU_stmt KD KI KG librep hp GZCLOSE_STACK_SU.
  Hypothesis HPUT : hput_siteSU_stmt KD KI KG gz_defrep gz_infrep gz_rhinv gz_whinv librep hp GZCLOSE_STACK_SU.
  Hypothesis GZS_LE : 0 <= GZCLOSE_STACK_SU <= GzCloseS.GZCLOSE_STACK_S.
   
  Hypothesis Z20S : zstepS 20%N = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_inf_push raw_malloc raw_free ps_so set_so_ps.
  Hypothesis BK20S : BudLift.bud_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 20%N.
  Hypothesis BKK20S : BlkLift.blk_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 20%N.
   
  Hypothesis WANT : want_inf_site_stmtOSU_stmt gz_defrep gz_infrep gz_rhinv gz_whinv librep hp GZCLOSE_STACK_SU.
  Hypothesis STAGE : stage_sitePSU_stmt librep hp.
  Hypothesis INFL : inflate_sitePSU_stmt librep hp srep_inf trep tfp hfp.
  Hypothesis NOTE : note_siteGSU_stmt.
  Hypothesis REP : report_siteGPSU_stmt.
  Hypothesis NCNT : note_counters_siteASU_stmt.
  Hypothesis MSG : note_msg_siteOSU_stmt.
  Hypothesis RIH : report_ihdr_siteSU.report_ihdr_siteSU_stmt.
  Hypothesis KEEPC : keep_cur_infOSU_stmt gz_defrep gz_infrep gz_rhinv gz_whinv librep hp GZCLOSE_STACK_SU.
   
  Lemma wi_depthSU20 : want_inf_site_stmtOSU.WI_DEPTH_SU GZCLOSE_STACK_SU <= 20592.
  Proof using GZS_LE.
    pose proof GZS_LE as G. unfold GzCloseS.GZCLOSE_STACK_S in G.
    unfold want_inf_site_stmtOSU.WI_DEPTH_SU, want_inf_site_stmtOSU.WI_FRAME_SU, hput_siteSU.HPUT_DEPTH_SU, kill_stmtSU.KILL_STACK_SU.
    lazymatch goal with |- context [Z.max SU_VNOTE_DEPTH ?e] =>
      assert (CV : (Z.max SU_VNOTE_DEPTH e <=? 16384) = true) by (vm_compute; reflexivity) end.
    apply Z.leb_le in CV. lia.
  Qed.
   
  Lemma SU_A20_of_core :
    arm_stmtSUx zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 20%N ->
    SU_A20.SU_A20_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof using BK20S BKK20S.
    intros CORE. unfold SU_A20.SU_A20_stmt.
    eapply arm_stmtSUxB_of0; [exact CORE| exact BK20S| exact BKK20S].
  Qed.
   
   
  Lemma infpush20_tail_SU :
    forall (F : actxSU)
      (d : DS)
      (st : PState)
      (s8 : word)
      (s9 : word)
      (s10 : word)
      (s11 : word)
      (sv : list word)
      (loc : list byte)
      (m : mem)
      (LOK0 : GzLocaleP.LOCALE_OK psegsUS m (Z_to_bv 64 RATP))
      (AOK : suactx_ok F)
      (NB0 : d_nbits d = 0)
      (LSV : length sv = 13%nat)
      (SPD : Z)
      (E__SPD : SPD = ac_sp F - SU_DS_FRAME)
      (FS : (28 <= 20)%N -> SysState.sysm_file_size (zt_sys (d_t d)) <= SysState.FILE_MAX)
      (LA : list block)
      (LBL : list block)
      (HP : RHEAP st (ac_lb F ++ LA ++ LBL) m)
      (C6B : Malloc.c_brk (Malloc.s_ctx (ps_m st)) <> Malloc.BrkUntried)
      (IB1 : blk_addr (ac_buf F) <= ac_cfg F)
      (IB2 : ac_cfg F + zlength (d_cfg d) <= ac_pay F)
      (IB3 : ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F))
      (GZB : forall (i : N) (g : GzStateS.gzst), (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g) -> GzBoundS.gz_runU (d_steps d) g)
      (A16 : ac_sp F mod 16 = 0)
      (ALO : ATOP <= ac_lo F)
      (ALS : ac_lo F + ARM_STACK_SU <= SPD)
      (AAB : ac_sp F + SU_TR_FRAME <= ac_ab F)
      (AB47 : ac_ab F <= 2 ^ 47)
      (PKC : pk_cfg (ac_k F) = ac_cfg F)
      (RM1 : d_pc d <= d_fe d)
      (RM2 : d_alloc_n d + ARM_TICKS_MAX < 2 ^ 31)
      (RM3 : d_out_bytes d + ARM_OUT_MAX < 2 ^ 62)
      (AL : 140735332483072 <= ATOP)
      (AH : ATOP <= 140737479966720)
      (ESPD : SPD + SU_DS_FRAME = ac_sp F)
      (lo1 : list byte)
      (Elo1 : lo1 = firstn 128 loc)
      (hi1 : list byte)
      (Ehi1 : hi1 = firstn 112 (skipn 8 (skipn 128 loc)))
      (WDD : WI_DEPTH_SU GZCLOSE_STACK_SU <= ARM_STACK_SU)
      (KDD : keep_siteOSU.KEEP_DEPTH_SU GZCLOSE_STACK_SU <= ARM_STACK_SU)
      (slot : N)
      (hnv : Z)
      (ds : inflate_state)
      (d2 : DS)
      (st2 : PState)
      (m2 : mem)
      (pv : Z)
      (MF2 : mf (1 + GzCloseM.GZCLOSE_TICKS_S) d d2)
      (PVP : 0 < pv < 2 ^ 64)
      (SLT : (slot < 16)%N)
      (HNR : 0 <= hnv < 2 ^ 64)
      (C6B2 : Malloc.c_brk (Malloc.s_ctx (ps_m st2)) <> Malloc.BrkUntried)
      (IB12 : blk_addr (ac_buf F) <= ac_cfg F)
      (IB22 : ac_cfg F + zlength (d_cfg d2) <= ac_pay F)
      (IB32 : ac_pay F + zlength (d_prog d2) <= blk_addr (ac_buf F) + blk_size (ac_buf F))
      (GZB2 : forall (i : N) (g : GzStateS.gzst), (i < 16)%N -> h_p (nthN i (d_h d2) h_empty) = Some (ZO_gz g) -> GzBoundS.gz_runU (d_steps d2) g)
      (TIN : zt_in_ok (d_t d2) = true)
      (TOUT : zt_out_ok (d_t d2) = true)
      (T3 : zt_dict_ok (d_t d2) = true)
      (T4 : zt_win_ok (d_t d2) = true)
      (A2 : Z)
      (Y3 : 0 <= 8208)
      (Z1 : 0 < A2)
      (Z2 : A2 mod 16 = 0)
      (Z3 : 0 <= 16400)
      (Z4 : A2 + 16400 <= ATOP)
      (Z5 : A2 + 16400 <= 65536 \/ 1683456 <= A2)
      (PVR : 0 <= pv < 2 ^ 64)
      (PNZ : pv <> 0)
      (ONZ : A2 + 16 <> 0)
      (PRA : presSU F (winArmSU F) m m2)
      (inb : list Z)
      (d3 : DS)
      (m4 : mem)
      (c4 : vmc)
      (MF34 : mf 0 d2 d3)
      (ILEN : zlength inb <= 8192)
      (IBY : Forall (fun b : Z => 0 <= b < 256) inb)
      (PR34 : presSU F (winVSU F) m2 m4)
      (LA4 : list block)
      (LBL4 : list block)
      (HP4 : RHEAP st2 (ac_lb F ++ LA4 ++ LBL4) m4)
      (C6B4 : Malloc.c_brk (Malloc.s_ctx (ps_m st2)) <> Malloc.BrkUntried)
      (P3 : list byte)
      (EP3 : P3 = to_bytes (d_prog d3))
      (IB14 : blk_addr (ac_buf F) <= ac_cfg F)
      (IB24 : ac_cfg F + zlength (d_cfg d3) <= ac_pay F)
      (IB34 : ac_pay F + zlength (d_prog d3) <= blk_addr (ac_buf F) + blk_size (ac_buf F))
      (GZB4 : forall (i : N) (g : GzStateS.gzst), (i < 16)%N -> h_p (nthN i (d_h d3) h_empty) = Some (ZO_gz g) -> GzBoundS.gz_runU (d_steps d3) g)
      (PPOS4 : 0 < ac_pay F)
      (PTOP4 : ac_pay F + zlength (d_prog d3) <= ATOP)
      (G1 : mv_prog c4 = ac_pay F)
      (G2 : mv_prog_len c4 = zlength (d_prog d3))
      (G3 : mv_pc c4 = d_pc d3)
      (G4 : mv_op_off c4 = d_op_off d3)
      (G5 : mv_frame_end c4 = d_fe d3)
      (Grest : mv_cfg c4 = ac_cfg F /\ mv_cfg_len c4 = zlength (d_cfg d3) /\ mv_repeats c4 = d_repeats d3 /\ mv_terse c4 = zb (d_terse d3) /\ mv_step_max c4 = d_step_max d3 /\ mv_budget c4 = d_budget d3 /\ mv_steps c4 = d_steps d3 /\ mv_n_ok c4 = d_n_ok d3 /\ mv_n_liberr c4 = d_n_liberr d3 /\ mv_n_skip c4 = d_n_skip d3 /\ mv_saw_liberr c4 = zb (d_saw_liberr d3) /\ mv_last_rc c4 = d_last_rc d3 /\ mv_n_chk c4 = d_n_chk d3 /\ mv_n_fail c4 = d_n_fail d3 /\ mv_failed c4 = zb (d_failed d3) /\ mv_alloc_base c4 = d_alloc_base d3 /\ mv_out_bytes c4 = d_out_bytes d3 /\ mv_out_written c4 = d_out_written d3 /\ mv_digest c4 = d_digest d3 /\ mv_rng c4 = d_rng d3 /\ mv_live c4 = d_live d3 /\ hs_rel hp (d_h d3) (mv_h c4) /\ mv_bits c4 = d_bits d3 /\ mv_nbits c4 = d_nbits d3)
      (K3H : d_h d3 = d_h d2)
      (PV4 : nthN slot (pws c4) 0 = pv)
      (PVP4 : 0 < pv)
      (PVT4 : pv + 112 <= ATOP)
      (PAL4 : pv mod 8 = 0)
      (PL4 : Z.of_nat (length P3) = mv_prog_len c4)
      (PCFE4 : mv_pc c4 <= mv_frame_end c4)
      (FEPL4 : mv_frame_end c4 <= mv_prog_len c4)
      (PLO4 : mv_prog c4 + mv_prog_len c4 <= ac_lo F)
      (m5 : mem)
      (MU5 : munch [(ac_sp F + SU_V_OFF + 16, ac_sp F + SU_V_OFF + 24); (SPD - 32, SPD)] m4 m5)
      (WM5 : wmono psegsUS m4 m5)
      (u16p : Z)
      (Eu16p : u16p = H_u16.u16_pc c4 P3)
      (bnd : Z)
      (Ebnd : bnd = H_bounded.bounded_val c4 P3 16384)
      (OCV : Z.of_N (A26D.boundedD SC_OUT d3).1 = bnd)
      (d4 : DS)
      (Ed4 : d4 = (A26D.boundedD SC_OUT d3).2)
      (KbP : d_prog d4 = d_prog d3)
      (KbC : d_cfg d4 = d_cfg d3)
      (KbF : d_fe d4 = d_fe d3)
      (KbH : d_h d4 = d_h d3)
      (KbT : d_t d4 = d_t d3)
      (KbA : d_arena d4 = d_arena d3)
      (KbB : d_blocks d4 = d_blocks d3)
      (KbS : d_sched32 d4 = d_sched32 d3)
      (KbN : d_alloc_n d4 = d_alloc_n d3)
      (KbO : d_out_bytes d4 = d_out_bytes d3)
      (KbW : d_out_written d4 = d_out_written d3)
      (KbD : d_digest d4 = d_digest d3)
      (KbTE : d_terse d4 = d_terse d3)
      (SS4 : d_steps d4 = d_steps d3)
      (m6 : mem)
      (MU6 : munch [(ac_sp F + SU_V_OFF + 16, ac_sp F + SU_V_OFF + 24)] m5 m6)
      (WM6 : wmono psegsUS m5 m6)
      (pc6 : Z)
      (Epc6 : pc6 = U_u8.u8_pc (set_pc c4 u16p))
      (d5 : DS)
      (fl8 : Z)
      (Efl8 : fl8 = U_u8.u8_val (set_pc c4 u16p) P3)
      (EU5 : A26D.u8D d4 = (fl8, d5))
      (K5P : d_prog d5 = d_prog d4)
      (K5C : d_cfg d5 = d_cfg d4)
      (K5F : d_fe d5 = d_fe d4)
      (K5H : d_h d5 = d_h d4)
      (K5T : d_t d5 = d_t d4)
      (K5A : d_arena d5 = d_arena d4)
      (K5B : d_blocks d5 = d_blocks d4)
      (K5S : d_sched32 d5 = d_sched32 d4)
      (K5N : d_alloc_n d5 = d_alloc_n d4)
      (K5O : d_out_bytes d5 = d_out_bytes d4)
      (K5W : d_out_written d5 = d_out_written d4)
      (K5D : d_digest d5 = d_digest d4)
      (K5TE : d_terse d5 = d_terse d4)
      (SS5 : d_steps d5 = d_steps d4)
      (FLR8 : 0 <= fl8 < 256)
      (FLR7 : 0 <= fl8 mod 5 < 5)
      (CAPR : 0 <= bnd <= 16384)
      (NINR : 0 <= zlength inb <= 8192)
      (sp1 : bptr)
      (SA : Z)
      (St : Z)
      (INs : In (sp1, SA, St) (lib_arena LA4))
      (PVA : pv = SA + 16)
      (PVE : pv + 112 <= SA + St)
      (Q1 : 0 < SA)
      (Q2 : SA mod 16 = 0)
      (Q3 : 0 <= St)
      (Q4 : SA + St <= ATOP)
      (Q5 : SA + St <= 65536 \/ 1683456 <= SA)
      (STI : 65536 <= SU_IP_STATICS /\ SU_IP_STATICS + 88 <= 1683456)
      (PVS : pv + 40 <= SU_IP_STATICS \/ SU_IP_STATICS + 88 <= pv)
      (m7 : mem)
      (MU7 : munch [(pv, pv + 12); (pv + 24, pv + 36)] m6 m7)
      (WM7 : wmono psegsUS m6 m7)
      (PWS6 : nthN slot (pws (set_pc c4 pc6)) 0 = pv)
      (loc7 : list byte)
      (Eloc7 : loc7 = cells_bytes [CB 128 lo1; C8 (Z_to_bv 64 hnv); CB 112 hi1])
      (TIN4 : zt_in_ok (d_t d3) = true)
      (TOUT4 : zt_out_ok (d_t d3) = true)
      (T34 : zt_dict_ok (d_t d3) = true)
      (T44 : zt_win_ok (d_t d3) = true)
      (R143 : 0 <= 8208)
      (PC3 : d_pc d3 <= d_fe d3)
      (MF4' : mf 0 d3 d4)
      (PC4 : d_pc d4 <= d_fe d4)
      (MF5' : mf 0 d4 d5)
      (AN5 : d_alloc_n d5 + ZIF_TICKS_SU < 2 ^ 31)
      (FLRG : Z_NO_FLUSH <= su20_flush (fl8 mod 5) <= Z_TREES)
      (ist' : inflate_state)
      (zr : ZRet)
      (hd' : GzHeader.gz_header)
      (d6 : DS)
      (m8 : mem)
      (nb : list (N * (bptr * Z)))
      (RCR : - 2 ^ 31 <= zr_rc zr < 2 ^ 31)
      (ED6 : d6 = sd_alloc_n (sd_blocks d5 (nb ++ d_blocks d5)) (d_alloc_n d6))
      (AN6L : d_alloc_n d5 <= d_alloc_n d6)
      (AN6H : d_alloc_n d6 <= d_alloc_n d5 + ZIF_TICKS_SU)
      (NBR : forall b : N, In b (map fst nb) -> d_alloc_n d5 <= Z.of_N b < d_alloc_n d6)
      (e'' : handle zobj)
      (Ee'' : e'' = {| h_kind := K_INF; h_p := Some (ZO_inf (zr_strm zr) ist'); h_n := hnv |})
      (Dt : DS)
      (EDt : Dt = sd_h (hd_put_sync_dSU (is_head ds) hd' d6) (set_nthN slot (d_h (hd_put_sync_dSU (is_head ds) hd' d6)) e''))
      (PR78 : presSU F (winVSU F) m7 m8)
      (CONR : -4 <= zr_consumed zr <= zlength inb)
      (OUTR : zlength (zr_output zr) <= bnd)
      (OUTB : Forall (fun b : Z => 0 <= b < 256) (zr_output zr))
      (WF8 : vm_wf Dt)
      (IB18 : blk_addr (ac_buf F) <= ac_cfg F)
      (IB28 : ac_cfg F + zlength (d_cfg Dt) <= ac_pay F)
      (IB38 : ac_pay F + zlength (d_prog Dt) <= blk_addr (ac_buf F) + blk_size (ac_buf F))
      (GZB8 : forall (i : N) (g : GzStateS.gzst), (i < 16)%N -> h_p (nthN i (d_h Dt) h_empty) = Some (ZO_gz g) -> GzBoundS.gz_runU (d_steps Dt) g)
      (m9 : mem)
      (Em9 : m9 = m8)
      (c9 : vmc)
      (Ec9 : c9 = set_pc c4 pc6)
      (MU9 : munch [] m8 m9)
      (WM9 : wmono psegsUS m8 m9)
      (PWS9 : nthN slot (pws c9) 0 = pv)
      (EHP : d_h (hd_put_sync_dSU (is_head ds) hd' d6) = d_h d5)
      (NTHT : nthN slot (d_h Dt) h_empty = e'')
      (DIt : dinv Dt)
      (EOBt : d_out_bytes Dt = d_out_bytes d5)
      (OBM2 : d_out_bytes Dt + 239 * 9 < 2 ^ 63)
      (VDH : forall (l : list Z) (D : DS), d_h (PA_model.vnote_d true l D) = d_h D)
      (VOBg : forall (l : list Z) (D : DS), d_out_bytes (PA_model.vnote_d true l D) = d_out_bytes D + zlength l)
      (FL : forall x : list Z, zlength (firstn 239 x) <= 239)
      (m10 : mem)
      (L1 : list Z)
      (EL1 : L1 = push_lineS10 (WB_OF hnv) (su20_flush (fl8 mod 5)) (zlength inb) bnd (zr_rc zr) (zlength inb - zr_consumed zr))
      (PR10 : presSU F (winVSU F) m9 m10)
      (LL1 : zlength L1 <= 239)
      (SO10 : rw_cells psegsUS m10 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))])
      (WF10 : vm_wf (PA_model.vnote_d true L1 Dt))
      (IB110 : blk_addr (ac_buf F) <= ac_cfg F)
      (IB210 : ac_cfg F + zlength (d_cfg (PA_model.vnote_d true L1 Dt)) <= ac_pay F)
      (IB310 : ac_pay F + zlength (d_prog (PA_model.vnote_d true L1 Dt)) <= blk_addr (ac_buf F) + blk_size (ac_buf F))
      (GZB10 : forall (i : N) (g : GzStateS.gzst), (i < 16)%N -> h_p (nthN i (d_h (PA_model.vnote_d true L1 Dt)) h_empty) = Some (ZO_gz g) -> GzBoundS.gz_runU (d_steps (PA_model.vnote_d true L1 Dt)) g)
      (OUT10 : bytes_at psegsUS m10 (A2 + 16) (to_bytes (zr_output zr)))
      (m11 : mem)
      (L2 : list DslBytes.byte)
      (EL2 : L2 = firstn 239 (report_line (s "inf_push") (zr_rc zr) (zr_output zr)))
      (PR11 : presSU F (winVSU F) m10 m11)
      (MU11 : munch (noteW_GSU F SPD) m10 m11)
      (WM11 : wmono psegsUS m10 m11)
      (LL2 : zlength L2 <= 239)
      (PV11 : forall cc : vmc, pws cc = pws c9 -> nthN slot (pws cc) 0 = pv)
      (TIR11 : 0 <= zs_total_in (zr_strm zr) < 2 ^ 64)
      (TOR11 : 0 <= zs_total_out (zr_strm zr) < 2 ^ 64)
      (ADR11 : 0 <= zs_adler (zr_strm zr) < 2 ^ 64)
      (DTR11 : - 2 ^ 31 <= zs_data_type (zr_strm zr) < 2 ^ 31)
      (WF11 : vm_wf (PA_model.vnote_d true L2 (PA_model.vnote_d true L1 Dt)))
      (IB111 : blk_addr (ac_buf F) <= ac_cfg F)
      (IB211 : ac_cfg F + zlength (d_cfg (PA_model.vnote_d true L2 (PA_model.vnote_d true L1 Dt))) <= ac_pay F)
      (IB311 : ac_pay F + zlength (d_prog (PA_model.vnote_d true L2 (PA_model.vnote_d true L1 Dt))) <= blk_addr (ac_buf F) + blk_size (ac_buf F))
      (GZB11 : forall (i : N) (g : GzStateS.gzst), (i < 16)%N -> h_p (nthN i (d_h (PA_model.vnote_d true L2 (PA_model.vnote_d true L1 Dt))) h_empty) = Some (ZO_gz g) -> GzBoundS.gz_runU (d_steps (PA_model.vnote_d true L2 (PA_model.vnote_d true L1 Dt))) g)
      (m12 : mem)
      (L3 : list Z)
      (EL3 : L3 = cnt_lineS10 (zs_total_in (zr_strm zr)) (zs_total_out (zr_strm zr)) (zs_adler (zr_strm zr)) (zs_data_type (zr_strm zr)))
      (PR12 : presSU F (winVSU F) m11 m12)
      (MU12 : munch (noteW_GSU F SPD) m11 m12)
      (WM12 : wmono psegsUS m11 m12)
      (LL3 : zlength L3 <= 239)
      (WF12 : vm_wf (PA_model.vnote_d true L3 (PA_model.vnote_d true L2 (PA_model.vnote_d true L1 Dt))))
      (IB112 : blk_addr (ac_buf F) <= ac_cfg F)
      (IB212 : ac_cfg F + zlength (d_cfg (PA_model.vnote_d true L3 (PA_model.vnote_d true L2 (PA_model.vnote_d true L1 Dt)))) <= ac_pay F)
      (IB312 : ac_pay F + zlength (d_prog (PA_model.vnote_d true L3 (PA_model.vnote_d true L2 (PA_model.vnote_d true L1 Dt)))) <= blk_addr (ac_buf F) + blk_size (ac_buf F))
      (GZB12 : forall (i : N) (g : GzStateS.gzst), (i < 16)%N -> h_p (nthN i (d_h (PA_model.vnote_d true L3 (PA_model.vnote_d true L2 (PA_model.vnote_d true L1 Dt)))) h_empty) = Some (ZO_gz g) -> GzBoundS.gz_runU (d_steps (PA_model.vnote_d true L3 (PA_model.vnote_d true L2 (PA_model.vnote_d true L1 Dt)))) g)
      (PV8 : pv mod 8 = 0)
      (st13a : PState)
      (m13a : mem)
      (L4 : list Z)
      (EL4 : L4 = nm_linePSU (zr_strm zr))
      (C13a : vmc)
      (D4n : DS)
      (ED4n : D4n = PA_model.vnote_d true L4 (PA_model.vnote_d true L3 (PA_model.vnote_d true L2 (PA_model.vnote_d true L1 Dt))))
      (MC13a : MemInvSUc librep hp F D4n st13a m13a C13a)
      (PR13a : presSU F (winVSU F) m12 m13a)
      (MU13a : munch (noteW_GSU F SPD) m12 m13a)
      (WM13a : wmono psegsUS m12 m13a)
      (LL4 : zlength L4 <= 239)
      (PW13a : pws C13a = pws c9)
      (RIHF : Forall (fun l : list Z => zlength l <= 239) (RihLinesS.rih_lines (d_t D4n)))
      (RIHN : (length (RihLinesS.rih_lines (d_t D4n)) <= 4)%nat)
      (OB4n : d_out_bytes D4n + 4 * 239 < 2 ^ 63)
      (d13 : DS)
      (st13 : PState)
      (w0r : word)
      (w1r : word)
      (w2r : word)
      (w3r : word)
      (w4r : word)
      (w5r : word)
      (w6r : word)
      (w7r : word)
      (w8r : word)
      (w9r : word)
      (w10r : word)
      (w11r : word)
      (w12r : word)
      (w13r : word)
      (w14r : word)
      (FR13 : bvmap 5 word)
      (fc13 : bv 32)
      (m13 : mem)
      (FC13 : frm0 fc13)
      (Ed13 : ((), d13).2 = report_ihdr_siteSU.vnotes_d_SU (RihLinesS.rih_lines (d_t D4n)) D4n)
      (MC13 : MemInvSUc librep hp F ((), d13).2 st13 m13 (report_ihdr_siteSU.vnotes_vmc_SU (RihLinesS.rih_lines (d_t D4n)) C13a))
      (FRc13 : rw_cells psegsUS m13 SPD (CB 248 loc7 :: map C8 sv))
      (PR13 : presSU F (winVSU F) m13a m13)
      (MU13 : munch (noteW_GSU F SPD) m13a m13)
      (WM13 : wmono psegsUS m13a m13),
    implM psegsUS ((ZArmsD.keepD raw_malloc raw_free K_RAW (zr_output zr);;; ret (if (zr_rc zr =? Z_OK) || (zr_rc zr =? Z_STREAM_END) then DSL_OK else DSL_LIBERR)) d13) st13 (arm_postSU librep hp F 20 d m sv (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) (MS (mkR (Z_to_bv 64 SU_IP_RET_RIH) (wz SPD) (wz (ac_gp F)) (wz RATP) w0r w1r w2r (Z_to_bv 64 (ac_sp F + SU_V_OFF)) (Z_to_bv 64 (zlength inb)) w3r w4r w5r w6r w7r w8r w9r w10r (Z_to_bv 64 pv) (Z_to_bv 64 bnd) (Z_to_bv 64 (zr_rc zr)) (Z_to_bv 64 (su20_flush (fl8 mod 5))) (Z_to_bv 64 (zlength (zr_output zr))) (Z_to_bv 64 SU_IP_STATICS) s8 s9 s10 s11 w11r w12r w13r w14r) FR13 (ret_pc (Z_to_bv 64 SU_IP_RET_RIH)) fc13 None m13 (seg_rom psegsUS)).
  Proof using HPUT KEEPC KILL.
    intros F d st s8 s9 s10 s11 sv loc m LOK0 AOK NB0 LSV SPD E__SPD FS LA LBL HP C6B IB1 IB2 IB3 GZB A16 ALO ALS AAB AB47 PKC RM1 RM2 RM3 AL AH ESPD lo1 Elo1 hi1 Ehi1 WDD KDD slot hnv ds d2 st2 m2 pv MF2 PVP SLT HNR C6B2 IB12 IB22 IB32 GZB2 TIN TOUT T3 T4 A2 Y3 Z1 Z2 Z3 Z4 Z5 PVR PNZ ONZ PRA inb d3 m4 c4 MF34 ILEN IBY PR34 LA4 LBL4 HP4 C6B4 P3 EP3 IB14 IB24 IB34 GZB4 PPOS4 PTOP4 G1 G2 G3 G4 G5 Grest K3H PV4 PVP4 PVT4 PAL4 PL4 PCFE4 FEPL4 PLO4 m5 MU5 WM5 u16p Eu16p bnd Ebnd OCV d4 Ed4 KbP KbC KbF KbH KbT KbA KbB KbS KbN KbO KbW KbD KbTE SS4 m6 MU6 WM6 pc6 Epc6 d5 fl8 Efl8 EU5 K5P K5C K5F K5H K5T K5A K5B K5S K5N K5O K5W K5D K5TE SS5 FLR8 FLR7 CAPR NINR sp1 SA St INs PVA PVE Q1 Q2 Q3 Q4 Q5 STI PVS m7 MU7 WM7 PWS6 loc7 Eloc7 TIN4 TOUT4 T34 T44 R143 PC3 MF4' PC4 MF5' AN5 FLRG ist' zr hd' d6 m8 nb RCR ED6 AN6L AN6H NBR e'' Ee'' Dt EDt PR78 CONR OUTR OUTB WF8 IB18 IB28 IB38 GZB8 m9 Em9 c9 Ec9 MU9 WM9 PWS9 EHP NTHT DIt EOBt OBM2 VDH VOBg FL m10 L1 EL1 PR10 LL1 SO10 WF10 IB110 IB210 IB310 GZB10 OUT10 m11 L2 EL2 PR11 MU11 WM11 LL2 PV11 TIR11 TOR11 ADR11 DTR11 WF11 IB111 IB211 IB311 GZB11 m12 L3 EL3 PR12 MU12 WM12 LL3 WF12 IB112 IB212 IB312 GZB12 PV8 st13a m13a L4 EL4 C13a D4n ED4n MC13a PR13a MU13a WM13a LL4 PW13a RIHF RIHN OB4n d13 st13 w0r w1r w2r w3r w4r w5r w6r w7r w8r w9r w10r w11r w12r w13r w14r FR13 fc13 m13 FC13 Ed13 MC13 FRc13 PR13 MU13 WM13.
    subst SPD. set (SPD := ac_sp F - SU_DS_FRAME) in *. subst Dt e''. set (e'' := {| h_kind := K_INF; h_p := Some (ZO_inf (zr_strm zr) ist'); h_n := hnv |}) in *. set (Dt := sd_h (hd_put_sync_dSU (is_head ds) hd' d6) (set_nthN slot (d_h (hd_put_sync_dSU (is_head ds) hd' d6)) e'')) in *. subst D4n. set (D4n := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d true L4 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d true L3 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d true L2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d true L1 Dt)))) in *.
    cbn [snd] in Ed13. subst d13.
    

    pose proof MC13a as (_ & _ & _ & _ & WF13a & _).
    pose proof (vw_cur _ WF13a) as (_ & PC4n & _).
    set (D13 := report_ihdr_siteSU.vnotes_d_SU (RihLinesS.rih_lines (d_t D4n)) D4n) in *.
    assert (MFr4 : mf 4 D4n D13).
    { unfold D13. eapply mf_mono; [exact (vnotes_mfU20 _ _ RIHF PC4n)| clear - RIHN; lia]. }
    assert (NTH13 : nthN slot (d_h D13) h_empty = e'').
    { unfold D13. rewrite vnotes_hU20. unfold D4n. rewrite !VDH. exact NTHT. }
    rewrite (ret_pc_even SU_IP_RET_RIH) by (unfold SU_IP_RET_RIH; cbn; lia).
     
    pose proof (vnote_ob_stepS10 L1 Dt LL1) as QB1.
    pose proof (vnote_ob_stepS10 L2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d true L1 Dt) LL2) as QB2.
    pose proof (vnote_ob_stepS10 L3 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d true L2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d true L1 Dt)) LL3) as QB3.
    assert (DI4n : dinv D4n).
    { unfold D4n.
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d_dinv; [exact LL4| clear - QB1 QB2 QB3 OBM2; lia|].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d_dinv; [exact LL3| clear - QB1 QB2 OBM2; lia|].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d_dinv; [exact LL2| clear - QB1 OBM2; lia|].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d_dinv; [exact LL1| clear - OBM2; lia|].
      exact DIt. }
    assert (DI13 : dinv D13).
    { unfold D13. apply vnotes_dinvU20; [exact RIHF| clear - OB4n RIHN; lia| exact DI4n]. }
    clearbody D13.
    

    cbn [snd] in MC13.
    lazymatch type of MC13 with MemInvSUc _ _ _ _ _ _ ?cc => set (C13 := cc) in * end.
    assert (PW13 : nthN slot (pws C13) 0 = pv).
    { apply PV11. rewrite <- PW13a. unfold C13, pws. rewrite ?vnotes_vmc_hU20, ?vnote_vmc_f_hU20. reflexivity. }
    clearbody C13.
    destruct MC13 as (LA13 & LBL13 & V13 & REL13 & WF13 & CH13 & SCR13 & HP13 & C6B13 & LR13 & AEF13 & SO13b & PAY13 & CFG13
                        & IB113 & IB213 & IB313 & ERR13 & UP13 & UR13 & SYS13 & SB13 & MEMI13 & ST13 & AUX13 & GZB13).
    lazymatch type of GZB13 with _ /\ _ => destruct GZB13 as [GZB13 ASTRm13] | _ => idtac end.
    pose proof (vw_cur _ WF13) as (_ & PC13 & _).
     
    assert (SO13 : rw_cells psegsUS m13 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]).
    { eapply rw_cells_transport;
        [eapply rw_cells_transport; [eapply rw_cells_transport; [eapply rw_cells_transport; [exact SO10| exact MU11| exact WM11|]
                                                                 | exact MU12| exact WM12|]| exact MU13a| exact WM13a|]
        | exact MU13| exact WM13|];
        cbn; clear - AL ALO ALS A16 AAB AB47; cbv [PDSL_STATICS] in *; unfold SPD, SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU, SU_TR_FRAME in *; lia. }
    assert (OUT13 : bytes_at psegsUS m13 (A2 + 16) (to_bytes (zr_output zr))).
    { eapply bytes_at_transport; [eapply bytes_at_transport; [eapply bytes_at_transport; [eapply bytes_at_transport; [exact OUT10| exact MU11|]
                                    | exact MU12|]| exact MU13a|]| exact MU13|];
        rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.ModelInv.length_to_bytes; cbn;
        clear - Z1 Z2 Z3 Z4 Z5 AH AL ALO ALS A16 OUTR CAPR; unfold zlength in OUTR; unfold SU_V_OFF, SPD, SU_DS_FRAME, ARM_STACK_SU in *; lia. }
     
    pose proof SCR13 as (_ & _ & _ & _ & LA0' & pp1 & pp2 & pp3 & pp4 & A1' & A2' & A3' & A4' & _ & _ & _ & ELA13 & SCC13 & _ & _ & _).
    pose proof (proj1 (rw_cells_app psegsUS _ _ [_] _) SCC13) as [_ SCC234]. cbn [cells_size csize Nat.add] in SCC234.
    pose proof (proj1 (rw_cells_app psegsUS _ _ [_] _) SCC234) as [SD16 _].
    replace (PDSL_STATICS + 8 + Z.of_nat 8) with (PDSL_STATICS + 16) in SD16 by lia.
    assert (IN2L13 : In (pp2, A2', 16400) (ac_lb F ++ LA13 ++ LBL13)).
    { apply in_or_app; right; apply in_or_app; left; rewrite ELA13; apply in_or_app; right; right; right; left; reflexivity. }
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP13 IN2L13) as (X1 & X2 & X3 & X4 & X5). cbn in X1, X2, X3, X4, X5.
    assert (EA2 : A2' = A2).
    { pose proof (rw_cells_C8_eqS10 _ _ _ _ SD16 SO13) as E. apply (f_equal bv_unsigned) in E.
      rewrite !unsigned_lit in E by (clear - X1 X4 Z1 Z4 AH; lia). clear - E; lia. }
    subst A2'.
    assert (WV : forall a, winVSU F a -> winArmSU F a) by (intros a X; left; exact X).
    assert (PR45 : presSU F (winArmSU F) m4 m5).
    { eapply (presS_store2_10 F st (LA ++ LBL) m m4 m5 (winArmSU F) (ac_sp F + SU_V_OFF + 16) (ac_sp F + SU_V_OFF + 24) (SPD - 32) SPD);
        [exact HP| exact AOK| clear; unfold SU_V_OFF, SU_DS_FRAME; lia| clear - ALO ALS; unfold ARM_STACK_SU in *; lia| unfold SPD; lia
        | exact MU5| exact WM5|].
      intros a Ha. left. unfold winVSU. clear - Ha. lia. }
    assert (PR56 : presSU F (winArmSU F) m5 m6).
    { eapply (presS_store10g F st (LA ++ LBL) m m5 m6 (winArmSU F) (ac_sp F + SU_V_OFF + 16) (ac_sp F + SU_V_OFF + 24));
        [exact HP| exact AOK| clear; unfold SU_V_OFF, SU_DS_FRAME; lia| exact MU6| exact WM6|].
      intros a Ha. left. unfold winVSU. clear - Ha. lia. }
    assert (PR67 : presSU F (winVSU F) m6 m7).
    { eapply (presS_curS10 F _ LA4 LBL4 m4 m6 m7 (sp1, SA, St) pv [(pv, pv + 12); (pv + 24, pv + 36)] HP4 AOK
                (in_lib_arena10 _ _ INs));
        [cbn [blk_addr blk_size fst snd]; clear - PVA PVE; lia| cbn [blk_addr blk_size fst snd]; clear - PVA PVE; lia
        | exact MU7| exact WM7| repeat constructor; cbn [fst snd]; clear - PVP4; lia]. }
    assert (PR89 : presSU F (winArmSU F) m8 m9).
    { eapply (presS_store10g F st (LA ++ LBL) m m8 m9 (winArmSU F) (ac_sp F + SU_V_OFF + 192) (ac_sp F + SU_V_OFF + 576));
        [exact HP| exact AOK| clear; unfold SU_V_OFF, SU_DS_FRAME; lia
        | eapply munch_weaken; [| exact MU9]; intros x Hx; cbn [outside] in Hx |- *; first [exact I| tauto| lia]
        | exact WM9|].
      intros a Ha. left. unfold winVSU. clear - Ha. lia. }
     
    pose proof (LocalePresSU.LOCALE_OK_presSU _ _ _ _ PRA LOK0) as LKc0.
    pose proof (LocalePresSU.LOCALE_OK_presSU _ _ _ _ PR34 LKc0) as LKc1.
    pose proof (LocalePresSU.LOCALE_OK_presSU _ _ _ _ PR45 LKc1) as LKc2.
    pose proof (LocalePresSU.LOCALE_OK_presSU _ _ _ _ PR56 LKc2) as LKc3.
    pose proof (LocalePresSU.LOCALE_OK_presSU _ _ _ _ PR67 LKc3) as LKc4.
    pose proof (LocalePresSU.LOCALE_OK_presSU _ _ _ _ PR78 LKc4) as LKc5.
    pose proof (LocalePresSU.LOCALE_OK_presSU _ _ _ _ PR89 LKc5) as LKc6.
    pose proof (LocalePresSU.LOCALE_OK_presSU _ _ _ _ PR10 LKc6) as LKc7.
    pose proof (LocalePresSU.LOCALE_OK_presSU _ _ _ _ PR11 LKc7) as LKc8.
    pose proof (LocalePresSU.LOCALE_OK_presSU _ _ _ _ PR12 LKc8) as LKc9.
    pose proof (LocalePresSU.LOCALE_OK_presSU _ _ _ _ PR13a LKc9) as LKc10.
    pose proof (LocalePresSU.LOCALE_OK_presSU _ _ _ _ PR13 LKc10) as LOK13.
     
    pose proof (vw_cur _ WF8) as (_ & PC5 & _).
    assert (PCt : d_pc Dt <= d_fe Dt) by exact PC5.
    pose proof (vw_cur _ WF10) as (_ & PCa & _).
    pose proof (vw_cur _ WF11) as (_ & PCb & _).
    pose proof (vw_cur _ WF12) as (_ & PCc & _).
     
    assert (PC5d : d_pc d5 <= d_fe d5) by (clear - MF5' PC4; pose proof (mf_pc _ _ _ MF5'); pose proof (mf_fe _ _ _ MF5'); lia).
    assert (MF56 : mf ZIF_TICKS_SU d5 d6).
    { rewrite ED6. unfold ZIF_TICKS_SU in AN6L, AN6H |- *.
      apply mf_hookU20; [lia| exact PC5d| clear - AN6L AN6H; lia]. }
    assert (MFp : mf 0 d6 (hd_put_sync_dSU (is_head ds) hd' d6)).
    { unfold hd_put_sync_dSU. destruct (is_head ds =? 0); [exact (mf_reflU20 _ _ _ MF56)| exact (mf_sd_tU20 _ _ _ _ MF56)]. }
    pose proof (hstore_mf0S10 _ _ _ (set_nthN slot (d_h (hd_put_sync_dSU (is_head ds) hd' d6)) e'') MFp) as MFh.
    change (mf 0 (hd_put_sync_dSU (is_head ds) hd' d6) Dt) in MFh.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d_mf true L1 Dt LL1 PCt) as MFn1.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d_mf true L2 _ LL2 PCa) as MFn2.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d_mf true L3 _ LL3 PCb) as MFn3.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d_mf true L4 _ LL4 PCc) as MFn4.
    pose proof (mf_trans _ _ _ _ _ MF2 MF34 ltac:(vm_compute; discriminate) ltac:(vm_compute; discriminate)) as MFa.
    pose proof (mf_trans _ _ _ _ _ MFa MF4' ltac:(vm_compute; discriminate) ltac:(vm_compute; discriminate)) as MFb.
    pose proof (mf_trans _ _ _ _ _ MFb MF5' ltac:(vm_compute; discriminate) ltac:(vm_compute; discriminate)) as MFc.
    pose proof (mf_trans _ _ _ _ _ MFc MF56 ltac:(vm_compute; discriminate) ltac:(vm_compute; discriminate)) as MFc6.
    pose proof (mf_trans _ _ _ _ _ MFc6 MFp ltac:(vm_compute; discriminate) ltac:(vm_compute; discriminate)) as MFcp.
    pose proof (mf_trans _ _ _ _ _ MFcp MFh ltac:(vm_compute; discriminate) ltac:(vm_compute; discriminate)) as MFd.
    pose proof (mf_trans _ _ _ _ _ MFd MFn1 ltac:(vm_compute; discriminate) ltac:(vm_compute; discriminate)) as MFe.
    pose proof (mf_trans _ _ _ _ _ MFe MFn2 ltac:(vm_compute; discriminate) ltac:(vm_compute; discriminate)) as MFf.
    pose proof (mf_trans _ _ _ _ _ MFf MFn3 ltac:(vm_compute; discriminate) ltac:(vm_compute; discriminate)) as MFg.
    pose proof (mf_trans _ _ _ _ _ MFg MFn4 ltac:(vm_compute; discriminate) ltac:(vm_compute; discriminate)) as MFi.
     
    pose proof (mf_trans _ _ _ _ _ MFi MFr4 ltac:(vm_compute; discriminate) ltac:(vm_compute; discriminate)) as MFir.
    assert (TK13 : d_alloc_n D13 + GzCloseM.GZCLOSE_TICKS_S < 2^31).
    { pose proof (mf_alloc_n _ _ _ MFir) as NA.
      match type of NA with _ <= _ <= _ + ?k => let k' := eval vm_compute in k in replace k with k' in NA by (vm_compute; reflexivity) end.
      clear - NA RM2. unfold ARM_TICKS_MAX, GzCloseM.GZCLOSE_TICKS_S in *. lia. }
     
    apply PA_fr_lib.implM_prefix'.
    eapply (su20_s10 _ SPD (ac_sp F + SU_V_OFF) (A2 + 16) (zlength (zr_output zr)) m13 FR13 fc13);
      [clear - Z1 Z4 AH; lia| exact MEMI13| unfold SU_IP_STATICS; exact SO13|].
    apply evt_done.
    eapply implMD_bind.
    { eapply (KEEPC KILL HPUT F SPD (CB 248 loc7 :: map C8 sv) D13 st13 m13 _ LA13 LBL13 K_RAW (zr_output zr) (A2 + 16)
                (pp2, A2, 16400) slot (zr_strm zr) ist' hnv pv).
       
      1: exact AOK. 1: exact V13. 1: exact REL13. 1: exact WF13. 1: exact CH13. 1: exact SCR13. 1: exact HP13. 1: exact C6B13.
      1: exact LR13. 1: exact AEF13. 1: exact SO13b. 1: exact PAY13. 1: exact CFG13. 1: exact IB113. 1: exact IB213.
      1: exact IB313. 1: exact ERR13. 1: exact UP13. 1: exact UR13. 1: exact SYS13. 1: exact SB13. 1: exact MEMI13.
      1: exact ST13. 1: exact AUX13. 1: lazymatch goal with |- _ /\ _ => exact (conj GZB13 ASTRm13) | |- _ => exact GZB13 end.
      1: exact FRc13.
      1: (cbn [cells_size csize]; rewrite cs_mapC8_10, LSV; clear - A16; unfold SPD, SU_DS_FRAME in *; lia).
      1: (clear - A16; unfold SPD, SU_DS_FRAME in *; lia).
      1: apply Z.le_refl.
      1: (clear - ALS KDD; lia).
      1: exact DI13.
      1: exact PC13.
      1: (left; reflexivity).
      1: exact OUTB.
      1: (clear - OUTR CAPR; lia).
      1: exact OUT13.
      1: exact IN2L13.
      1: (cbn [blk_addr blk_size fst snd]; clear; lia).
      1: (cbn [blk_addr blk_size fst snd]; clear - OUTR CAPR; lia).
      1: (vm_compute; reflexivity).
      1: exact FC13.
      1: exact SLT.
      1: exact NTH13.
      1: exact PW13.
      1: exact LOK13.
      1: exact TK13. }
    cbv beta. intros [] d14 st14 ms14 PO14.
    destruct PO14 as (ra14 & t0e & t1e & t2e & a0e & a1e & a2e & a3e & a4e & a5e & a6e & a7e & t3e & t4e & t5e & t6e
                      & FR14 & fc14 & m14 & c14 & -> & FC14 & MC14 & FRc14 & PR14 & DI14 & MF14 & CUR14 & CLR14).
    cbn [snd] in MC14, DI14, MF14, CLR14.
     
    destruct CUR14 as (ni14 & ai14 & no14 & ao14 & CUR14'). unfold zs_curwR in CUR14'.
    destruct CUR14' as (CN14 & CA14 & CO14 & CC14).
    change AddrUS.o_z_stream__next_in with 0 in CN14. rewrite Z.add_0_r in CN14.
    change AddrUS.o_z_stream__avail_in with 8 in CA14. change AddrUS.o_z_stream__next_out with 24 in CO14.
    change AddrUS.o_z_stream__avail_out with 32 in CC14.
    pose proof MC14 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MEMI14 & _ & _ & _).
    apply implMD_ret.
    rewrite (ret_pc_even SU_IP_RET_KEEP) by (unfold SU_IP_RET_KEEP; cbn; lia).
    eapply (su20_s11 _ SPD (ac_sp F + SU_V_OFF) (zr_rc zr) pv _ _ _ _ m14 FR14 fc14);
      [ clear - PVP4; lia
      | clear - PVT4 AH; lia
      | exact RCR
      | exact MEMI14
      | exact CN14 | exact CA14 | exact CO14 | exact CC14 | ].
    intros m15 y10 MU15 WM15 MI15 D0 D8 D24 D32.
    assert (MU15' : munch [(pv, pv + 8); (pv + 8, pv + 12); (pv + 24, pv + 32); (pv + 32, pv + 36)] m14 m15).
    { eapply munch_weaken; [| exact MU15]. intros x Hx. cbn [outside] in Hx |- *. clear - Hx. lia. }
    assert (ZC15 : zs_curwR m15 pv (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 0)).
    { unfold zs_curwR. change AddrUS.o_z_stream__next_in with 0. rewrite Z.add_0_r.
      change AddrUS.o_z_stream__avail_in with 8. change AddrUS.o_z_stream__next_out with 24.
      change AddrUS.o_z_stream__avail_out with 32. exact (conj D0 (conj D8 (conj D24 D32))). }
    destruct (CLR14 m15 MU15' WM15 MI15 ZC15) as (MC15 & PR1315).
     
    assert (FR15 : rw_cells psegsUS m15 SPD (CB 248 loc7 :: map C8 sv)).
    { eapply rw_cells_transport; [exact FRc14| exact MU15| exact WM15|]. cbn [cells_size csize]. rewrite cs_mapC8_10, LSV. cbn.
      clear - PVP4 PVT4 AL ALO ALS A16 AAB AB47. unfold SPD, SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU, SU_TR_FRAME in *. lia. }
    pose proof (proj1 (rw_cells_app psegsUS _ _ [_] _) FR15) as [LO15 SV15]. cbn [cells_size csize Nat.add] in SV15.
    replace (SPD + Z.of_nat 248) with (SPD + SU_DS_SAVES_OFF) in SV15 by (clear; unfold SU_DS_SAVES_OFF; lia).
     
    assert (PRall : presSU F (winArmSU F) m m15).
    { eapply PA_fr_lib.presSU_trans; [exact PRA|].
      eapply PA_fr_lib.presSU_trans; [eapply presS_mono10; [exact WV| exact PR34]|].
      eapply PA_fr_lib.presSU_trans; [exact PR45|].
      eapply PA_fr_lib.presSU_trans; [exact PR56|].
      eapply PA_fr_lib.presSU_trans; [eapply presS_mono10; [exact WV| exact PR67]|].
      eapply PA_fr_lib.presSU_trans; [eapply presS_mono10; [exact WV| exact PR78]|].
      eapply PA_fr_lib.presSU_trans; [exact PR89|].
      eapply PA_fr_lib.presSU_trans; [eapply presS_mono10; [exact WV| exact PR10]|].
      eapply PA_fr_lib.presSU_trans; [eapply presS_mono10; [exact WV| exact PR11]|].
      eapply PA_fr_lib.presSU_trans; [eapply presS_mono10; [exact WV| exact PR12]|].
      eapply PA_fr_lib.presSU_trans; [eapply presS_mono10; [exact WV| exact PR13a]|].
      eapply PA_fr_lib.presSU_trans; [eapply presS_mono10; [exact WV| exact PR13]|].
      eapply presS_mono10; [exact WV| exact PR1315]. }
    pose proof (mf_trans _ _ _ _ _ MFir MF14 ltac:(vm_compute; discriminate) ltac:(vm_compute; discriminate)) as MFall.
    pose proof (mf_arm_frame _ _ _ MFall ltac:(vm_compute; discriminate)) as AF14.
     
    apply evt_done.
    unfold arm_postSU. cbv beta iota.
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
   
  Lemma infpush20_mid_SU :
    forall (F : actxSU)
      (d : DS)
      (st : PState)
      (s4 : word)
      (s8 : word)
      (s9 : word)
      (s10 : word)
      (s11 : word)
      (sv : list word)
      (loc : list byte)
      (m : mem)
      (LOK0 : GzLocaleP.LOCALE_OK psegsUS m (Z_to_bv 64 RATP))
      (AOK : suactx_ok F)
      (NB0 : d_nbits d = 0)
      (LSV : length sv = 13%nat)
      (SPD : Z)
      (E__SPD : SPD = ac_sp F - SU_DS_FRAME)
      (FS : (28 <= 20)%N -> SysState.sysm_file_size (zt_sys (d_t d)) <= SysState.FILE_MAX)
      (LA : list block)
      (LBL : list block)
      (HP : RHEAP st (ac_lb F ++ LA ++ LBL) m)
      (C6B : Malloc.c_brk (Malloc.s_ctx (ps_m st)) <> Malloc.BrkUntried)
      (IB1 : blk_addr (ac_buf F) <= ac_cfg F)
      (IB2 : ac_cfg F + zlength (d_cfg d) <= ac_pay F)
      (IB3 : ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F))
      (GZB : forall (i : N) (g : GzStateS.gzst), (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g) -> GzBoundS.gz_runU (d_steps d) g)
      (A16 : ac_sp F mod 16 = 0)
      (ALO : ATOP <= ac_lo F)
      (ALS : ac_lo F + ARM_STACK_SU <= SPD)
      (AAB : ac_sp F + SU_TR_FRAME <= ac_ab F)
      (AB47 : ac_ab F <= 2 ^ 47)
      (PKC : pk_cfg (ac_k F) = ac_cfg F)
      (RM1 : d_pc d <= d_fe d)
      (RM2 : d_alloc_n d + ARM_TICKS_MAX < 2 ^ 31)
      (RM3 : d_out_bytes d + ARM_OUT_MAX < 2 ^ 62)
      (AL : 140735332483072 <= ATOP)
      (AH : ATOP <= 140737479966720)
      (ESPD : SPD + SU_DS_FRAME = ac_sp F)
      (lo1 : list byte)
      (Elo1 : lo1 = firstn 128 loc)
      (hi1 : list byte)
      (Ehi1 : hi1 = firstn 112 (skipn 8 (skipn 128 loc)))
      (WDD : WI_DEPTH_SU GZCLOSE_STACK_SU <= ARM_STACK_SU)
      (KDD : keep_siteOSU.KEEP_DEPTH_SU GZCLOSE_STACK_SU <= ARM_STACK_SU)
      (slot : N)
      (hnv : Z)
      (ds : inflate_state)
      (d2 : DS)
      (st2 : PState)
      (m2 : mem)
      (pv : Z)
      (MF2 : mf (1 + GzCloseM.GZCLOSE_TICKS_S) d d2)
      (PVP : 0 < pv < 2 ^ 64)
      (SLT : (slot < 16)%N)
      (HNR : 0 <= hnv < 2 ^ 64)
      (C6B2 : Malloc.c_brk (Malloc.s_ctx (ps_m st2)) <> Malloc.BrkUntried)
      (IB12 : blk_addr (ac_buf F) <= ac_cfg F)
      (IB22 : ac_cfg F + zlength (d_cfg d2) <= ac_pay F)
      (IB32 : ac_pay F + zlength (d_prog d2) <= blk_addr (ac_buf F) + blk_size (ac_buf F))
      (GZB2 : forall (i : N) (g : GzStateS.gzst), (i < 16)%N -> h_p (nthN i (d_h d2) h_empty) = Some (ZO_gz g) -> GzBoundS.gz_runU (d_steps d2) g)
      (TIN : zt_in_ok (d_t d2) = true)
      (TOUT : zt_out_ok (d_t d2) = true)
      (T3 : zt_dict_ok (d_t d2) = true)
      (T4 : zt_win_ok (d_t d2) = true)
      (A1 : Z)
      (A2 : Z)
      (Y1 : 0 < A1)
      (Y2 : A1 mod 16 = 0)
      (Y3 : 0 <= 8208)
      (Y4 : A1 + 8208 <= ATOP)
      (Y5 : A1 + 8208 <= 65536 \/ 1683456 <= A1)
      (Z1 : 0 < A2)
      (Z2 : A2 mod 16 = 0)
      (Z3 : 0 <= 16400)
      (Z4 : A2 + 16400 <= ATOP)
      (Z5 : A2 + 16400 <= 65536 \/ 1683456 <= A2)
      (PVR : 0 <= pv < 2 ^ 64)
      (PNZ : pv <> 0)
      (INZ : A1 + 16 <> 0)
      (ONZ : A2 + 16 <> 0)
      (PRA : presSU F (winArmSU F) m m2)
      (inb : list Z)
      (d3 : DS)
      (m4 : mem)
      (c4 : vmc)
      (K34 : PA_model.dkeep d2 d3)
      (MF34 : mf 0 d2 d3)
      (ILEN : zlength inb <= 8192)
      (IBY : Forall (fun b : Z => 0 <= b < 256) inb)
      (PR34 : presSU F (winVSU F) m2 m4)
      (LA4 : list block)
      (LBL4 : list block)
      (HP4 : RHEAP st2 (ac_lb F ++ LA4 ++ LBL4) m4)
      (C6B4 : Malloc.c_brk (Malloc.s_ctx (ps_m st2)) <> Malloc.BrkUntried)
      (P3 : list byte)
      (EP3 : P3 = to_bytes (d_prog d3))
      (IB14 : blk_addr (ac_buf F) <= ac_cfg F)
      (IB24 : ac_cfg F + zlength (d_cfg d3) <= ac_pay F)
      (IB34 : ac_pay F + zlength (d_prog d3) <= blk_addr (ac_buf F) + blk_size (ac_buf F))
      (GZB4 : forall (i : N) (g : GzStateS.gzst), (i < 16)%N -> h_p (nthN i (d_h d3) h_empty) = Some (ZO_gz g) -> GzBoundS.gz_runU (d_steps d3) g)
      (PPOS4 : 0 < ac_pay F)
      (PTOP4 : ac_pay F + zlength (d_prog d3) <= ATOP)
      (G1 : mv_prog c4 = ac_pay F)
      (G2 : mv_prog_len c4 = zlength (d_prog d3))
      (G3 : mv_pc c4 = d_pc d3)
      (G4 : mv_op_off c4 = d_op_off d3)
      (G5 : mv_frame_end c4 = d_fe d3)
      (Grest : mv_cfg c4 = ac_cfg F /\ mv_cfg_len c4 = zlength (d_cfg d3) /\ mv_repeats c4 = d_repeats d3 /\ mv_terse c4 = zb (d_terse d3) /\ mv_step_max c4 = d_step_max d3 /\ mv_budget c4 = d_budget d3 /\ mv_steps c4 = d_steps d3 /\ mv_n_ok c4 = d_n_ok d3 /\ mv_n_liberr c4 = d_n_liberr d3 /\ mv_n_skip c4 = d_n_skip d3 /\ mv_saw_liberr c4 = zb (d_saw_liberr d3) /\ mv_last_rc c4 = d_last_rc d3 /\ mv_n_chk c4 = d_n_chk d3 /\ mv_n_fail c4 = d_n_fail d3 /\ mv_failed c4 = zb (d_failed d3) /\ mv_alloc_base c4 = d_alloc_base d3 /\ mv_out_bytes c4 = d_out_bytes d3 /\ mv_out_written c4 = d_out_written d3 /\ mv_digest c4 = d_digest d3 /\ mv_rng c4 = d_rng d3 /\ mv_live c4 = d_live d3 /\ hs_rel hp (d_h d3) (mv_h c4) /\ mv_bits c4 = d_bits d3 /\ mv_nbits c4 = d_nbits d3)
      (K3H : d_h d3 = d_h d2)
      (PV4 : nthN slot (pws c4) 0 = pv)
      (PVP4 : 0 < pv)
      (PVT4 : pv + 112 <= ATOP)
      (PAL4 : pv mod 8 = 0)
      (PL4 : Z.of_nat (length P3) = mv_prog_len c4)
      (PCFE4 : mv_pc c4 <= mv_frame_end c4)
      (FEPL4 : mv_frame_end c4 <= mv_prog_len c4)
      (PLO4 : mv_prog c4 + mv_prog_len c4 <= ac_lo F)
      (m5 : mem)
      (MU5 : munch [(ac_sp F + SU_V_OFF + 16, ac_sp F + SU_V_OFF + 24); (SPD - 32, SPD)] m4 m5)
      (WM5 : wmono psegsUS m4 m5)
      (u16p : Z)
      (Eu16p : u16p = H_u16.u16_pc c4 P3)
      (bnd : Z)
      (Ebnd : bnd = H_bounded.bounded_val c4 P3 16384)
      (OCV : Z.of_N (A26D.boundedD SC_OUT d3).1 = bnd)
      (d4 : DS)
      (Ed4 : d4 = (A26D.boundedD SC_OUT d3).2)
      (KbP : d_prog d4 = d_prog d3)
      (KbC : d_cfg d4 = d_cfg d3)
      (KbF : d_fe d4 = d_fe d3)
      (KbH : d_h d4 = d_h d3)
      (KbT : d_t d4 = d_t d3)
      (KbA : d_arena d4 = d_arena d3)
      (KbB : d_blocks d4 = d_blocks d3)
      (KbS : d_sched32 d4 = d_sched32 d3)
      (KbN : d_alloc_n d4 = d_alloc_n d3)
      (KbO : d_out_bytes d4 = d_out_bytes d3)
      (KbW : d_out_written d4 = d_out_written d3)
      (KbD : d_digest d4 = d_digest d3)
      (KbTE : d_terse d4 = d_terse d3)
      (SS4 : d_steps d4 = d_steps d3)
      (m6 : mem)
      (MU6 : munch [(ac_sp F + SU_V_OFF + 16, ac_sp F + SU_V_OFF + 24)] m5 m6)
      (WM6 : wmono psegsUS m5 m6)
      (pc6 : Z)
      (Epc6 : pc6 = U_u8.u8_pc (set_pc c4 u16p))
      (d5 : DS)
      (fl8 : Z)
      (Efl8 : fl8 = U_u8.u8_val (set_pc c4 u16p) P3)
      (EU5 : A26D.u8D d4 = (fl8, d5))
      (K5P : d_prog d5 = d_prog d4)
      (K5C : d_cfg d5 = d_cfg d4)
      (K5F : d_fe d5 = d_fe d4)
      (K5H : d_h d5 = d_h d4)
      (K5T : d_t d5 = d_t d4)
      (K5A : d_arena d5 = d_arena d4)
      (K5B : d_blocks d5 = d_blocks d4)
      (K5S : d_sched32 d5 = d_sched32 d4)
      (K5N : d_alloc_n d5 = d_alloc_n d4)
      (K5O : d_out_bytes d5 = d_out_bytes d4)
      (K5W : d_out_written d5 = d_out_written d4)
      (K5D : d_digest d5 = d_digest d4)
      (K5TE : d_terse d5 = d_terse d4)
      (SS5 : d_steps d5 = d_steps d4)
      (FLR8 : 0 <= fl8 < 256)
      (FLR7 : 0 <= fl8 mod 5 < 5)
      (CAPR : 0 <= bnd <= 16384)
      (NINR : 0 <= zlength inb <= 8192)
      (sp1 : bptr)
      (SA : Z)
      (St : Z)
      (INs : In (sp1, SA, St) (lib_arena LA4))
      (PVA : pv = SA + 16)
      (PVE : pv + 112 <= SA + St)
      (Q1 : 0 < SA)
      (Q2 : SA mod 16 = 0)
      (Q3 : 0 <= St)
      (Q4 : SA + St <= ATOP)
      (Q5 : SA + St <= 65536 \/ 1683456 <= SA)
      (STI : 65536 <= SU_IP_STATICS /\ SU_IP_STATICS + 88 <= 1683456)
      (PVS : pv + 40 <= SU_IP_STATICS \/ SU_IP_STATICS + 88 <= pv)
      (m7 : mem)
      (y22 : word)
      (MU7 : munch [(pv, pv + 12); (pv + 24, pv + 36)] m6 m7)
      (WM7 : wmono psegsUS m6 m7)
      (Y22 : bv_unsigned y22 <> 0)
      (PWS6 : nthN slot (pws (set_pc c4 pc6)) 0 = pv)
      (MC7 : MemInvSUc librep hp F d5 st2 m7 (set_pc c4 pc6))
      (HN7 : rw_cells psegsUS m7 (SPD + 128) [C8 (wz hnv)])
      (loc7 : list byte)
      (Eloc7 : loc7 = cells_bytes [CB 128 lo1; C8 (wz hnv); CB 112 hi1])
      (TIN4 : zt_in_ok (d_t d3) = true)
      (TOUT4 : zt_out_ok (d_t d3) = true)
      (T34 : zt_dict_ok (d_t d3) = true)
      (T44 : zt_win_ok (d_t d3) = true)
      (R142 : A1 mod 16 = 0)
      (R141 : 0 < A1)
      (R143 : 0 <= 8208)
      (EA1 : A1 + 16 = A1 + 16)
      (R145 : A1 + 8208 <= 65536 \/ 1683456 <= A1)
      (R144 : A1 + 8208 <= ATOP)
      (SEPI : SA + St <= A1 \/ A1 + 8208 <= SA)
      (PC3 : d_pc d3 <= d_fe d3)
      (MF4' : mf 0 d3 d4)
      (PC4 : d_pc d4 <= d_fe d4)
      (DI5 : dinv d5)
      (MF5' : mf 0 d4 d5)
      (AN5 : d_alloc_n d5 + ZIF_TICKS_SU < 2 ^ 31)
      (FLRG : Z_NO_FLUSH <= su20_flush (fl8 mod 5) <= Z_TREES)
      (ist' : inflate_state)
      (zr : ZRet)
      (hd' : GzHeader.gz_header)
      (d6 : DS)
      (st6 : PState)
      (t0'' : word)
      (t1'' : word)
      (t2'' : word)
      (a1'' : word)
      (a2'' : word)
      (a3'' : word)
      (a4'' : word)
      (a5'' : word)
      (a6'' : word)
      (a7'' : word)
      (t3'' : word)
      (t4'' : word)
      (t5'' : word)
      (t6'' : word)
      (FR6 : bvmap 5 word)
      (fc8 : bv 32)
      (m8 : mem)
      (nb : list (N * (bptr * Z)))
      (junk' : list byte)
      (FC8 : frm0 fc8)
      (RCR : - 2 ^ 31 <= zr_rc zr < 2 ^ 31)
      (ED6 : d6 = sd_alloc_n (sd_blocks d5 (nb ++ d_blocks d5)) (d_alloc_n d6))
      (AN6L : d_alloc_n d5 <= d_alloc_n d6)
      (AN6H : d_alloc_n d6 <= d_alloc_n d5 + ZIF_TICKS_SU)
      (NBR : forall b : N, In b (map fst nb) -> d_alloc_n d5 <= Z.of_N b < d_alloc_n d6)
      (NDN : List.NoDup (map fst nb))
      (MC8 : MemInvSUc librep hp F (let d2 := hd_put_sync_dSU (is_head ds) hd' d6 in sd_h d2 (set_nthN slot (d_h d2) {| h_kind := K_INF; h_p := Some (ZO_inf (zr_strm zr) ist'); h_n := hnv |})) st6 m8 (set_pc c4 pc6))
      (FR8 : rw_cells psegsUS m8 SPD (CB 248 loc7 :: map C8 sv))
      (PR78 : presSU F (winVSU F) m7 m8)
      (CO8 : rw_cells psegsUS m8 (PDSL_STATICS + 16) [C8 (wz (A2 + 16))])
      (CONR : -4 <= zr_consumed zr <= zlength inb)
      (OUTR : zlength (zr_output zr) <= bnd)
      (OUTB : Forall (fun b : Z => 0 <= b < 256) (zr_output zr))
      (NI8 : rw_cells psegsUS m8 (nthN slot (pws (set_pc c4 pc6)) 0 + 0) [C8 (wz (A1 + 16 + zr_consumed zr))])
      (AI8 : rw_cells psegsUS m8 (nthN slot (pws (set_pc c4 pc6)) 0 + 8) [C4 (wz (zlength inb - zr_consumed zr))])
      (NO8 : rw_cells psegsUS m8 (nthN slot (pws (set_pc c4 pc6)) 0 + 24) [C8 (wz (A2 + 16 + zlength (zr_output zr)))])
      (AO8 : rw_cells psegsUS m8 (nthN slot (pws (set_pc c4 pc6)) 0 + 32) [C4 (wz (bnd - zlength (zr_output zr)))])
      (OUT8 : rw_cells psegsUS m8 (A2 + 16) [CB (length (zr_output zr)) (to_bytes (zr_output zr)); CB (Z.to_nat (bnd - zlength (zr_output zr))) junk']),
    implM psegsUS ((ZArmsGen.hd_put_sync (is_head ds) hd';;; ZArmsGen.hstore slot K_INF (ZO_inf (zr_strm zr) ist') hnv;;; znote ps_so set_so_ps (s "inf_push wb=" ++ sdecZ (WB_OF hnv) ++ s " flush=" ++ sdecZ (su20_flush (fl8 mod 5)) ++ s " in=" ++ udecZ (zlength inb) ++ s " cap=" ++ udecZ bnd ++ s " rc=" ++ sdecZ (zr_rc zr) ++ s " left=" ++ udecZ (zlength inb - zr_consumed zr) ++ nl);;; zreport ps_so set_so_ps (s "inf_push") (zr_rc zr) (zr_output zr);;; ZArmsGen.note_counters ps_so set_so_ps (zr_strm zr);;; ZArmsGen.note_msg ps_so set_so_ps (zr_strm zr);;; ZArmsGen.report_ihdr ps_so set_so_ps (s "hdr");;; ZArmsD.keepD raw_malloc raw_free K_RAW (zr_output zr);;; ret (if (zr_rc zr =? Z_OK) || (zr_rc zr =? Z_STREAM_END) then DSL_OK else DSL_LIBERR)) d6) st6 (arm_postSU librep hp F 20 d m sv (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) (MS (mkR (Z_to_bv 64 SU_IP_RET_INFL) (wz SPD) (wz (ac_gp F)) (wz RATP) t0'' t1'' t2'' (Z_to_bv 64 (ac_sp F + SU_V_OFF)) (Z_to_bv 64 (zlength inb)) (wz (zr_rc zr)) a1'' a2'' a3'' a4'' a5'' a6'' a7'' (Z_to_bv 64 (nthN slot (pws (set_pc c4 pc6)) 0)) (Z_to_bv 64 bnd) s4 (Z_to_bv 64 (su20_flush (fl8 mod 5))) y22 (Z_to_bv 64 SU_IP_STATICS) s8 s9 s10 s11 t3'' t4'' t5'' t6'') FR6 (ret_pc (Z_to_bv 64 SU_IP_RET_INFL)) fc8 None m8 (seg_rom psegsUS)).
  Proof using CUR_CNT HPUT KEEPC KILL LR_FRAME LR_INF_MSG LR_RIH LR_VM MSG NCNT NOTE REP RIH TW.
    intros F d st s4 s8 s9 s10 s11 sv loc m LOK0 AOK NB0 LSV SPD E__SPD FS LA LBL HP C6B IB1 IB2 IB3 GZB A16 ALO ALS AAB AB47 PKC RM1 RM2 RM3 AL AH ESPD lo1 Elo1 hi1 Ehi1 WDD KDD slot hnv ds d2 st2 m2 pv MF2 PVP SLT HNR C6B2 IB12 IB22 IB32 GZB2 TIN TOUT T3 T4 A1 A2 Y1 Y2 Y3 Y4 Y5 Z1 Z2 Z3 Z4 Z5 PVR PNZ INZ ONZ PRA inb d3 m4 c4 K34 MF34 ILEN IBY PR34 LA4 LBL4 HP4 C6B4 P3 EP3 IB14 IB24 IB34 GZB4 PPOS4 PTOP4 G1 G2 G3 G4 G5 Grest K3H PV4 PVP4 PVT4 PAL4 PL4 PCFE4 FEPL4 PLO4 m5 MU5 WM5 u16p Eu16p bnd Ebnd OCV d4 Ed4 KbP KbC KbF KbH KbT KbA KbB KbS KbN KbO KbW KbD KbTE SS4 m6 MU6 WM6 pc6 Epc6 d5 fl8 Efl8 EU5 K5P K5C K5F K5H K5T K5A K5B K5S K5N K5O K5W K5D K5TE SS5 FLR8 FLR7 CAPR NINR sp1 SA St INs PVA PVE Q1 Q2 Q3 Q4 Q5 STI PVS m7 y22 MU7 WM7 Y22 PWS6 MC7 HN7 loc7 Eloc7 TIN4 TOUT4 T34 T44 R142 R141 R143 EA1 R145 R144 SEPI PC3 MF4' PC4 DI5 MF5' AN5 FLRG ist' zr hd' d6 st6 t0'' t1'' t2'' a1'' a2'' a3'' a4'' a5'' a6'' a7'' t3'' t4'' t5'' t6'' FR6 fc8 m8 nb junk' FC8 RCR ED6 AN6L AN6H NBR NDN MC8 FR8 PR78 CO8 CONR OUTR OUTB NI8 AI8 NO8 AO8 OUT8.
    subst SPD. set (SPD := ac_sp F - SU_DS_FRAME) in *.
    unfold wz in *.
    unfold ATOP_MIN, ATOP_MAX in AL, AH.
    rewrite (ret_pc_even SU_IP_RET_INFL) by (unfold SU_IP_RET_INFL; cbn; lia).
    rewrite PWS6 in AI8. rewrite PWS6 in AO8. rewrite PWS6 in NI8. rewrite PWS6 in NO8. try rewrite PWS6.
     
    pose proof MC8 as (LA8 & LBL8 & V8 & REL8 & WF8 & CH8 & SCR8 & HP8 & C6B8 & LR8 & AEF8 & SO8 & PAY8 & CFG8 & IB18 & IB28 & IB38
                       & ERR8 & UP8 & UR8 & SYS8 & SB8 & MEMI8 & ST8 & AUX8 & GZB8).
    lazymatch type of GZB8 with _ /\ _ => destruct GZB8 as [GZB8 ASTRm8] | _ => idtac end.
    pose (m9 := m8). pose (c9 := set_pc c4 pc6).
    assert (MU9 : munch [] m8 m9) by exact (munch_refl [] m8).
    assert (WM9 : wmono psegsUS m8 m9) by exact (wmono_refl psegsUS m8).
    assert (MI9 : mem_inv psegsUS m9) by exact MEMI8.
    assert (PWS9 : nthN slot (pws c9) 0 = pv) by exact PWS6.
    set (e'' := {| h_kind := K_INF; h_p := Some (ZO_inf (zr_strm zr) ist'); h_n := hnv |}) in *.
    set (Dt := sd_h (hd_put_sync_dSU (is_head ds) hd' d6) (set_nthN slot (d_h (hd_put_sync_dSU (is_head ds) hd' d6)) e'')) in *.
    assert (MC9 : MemInvSUc librep hp F Dt st6 m9 c9) by exact MC8.
    assert (EHP : d_h (hd_put_sync_dSU (is_head ds) hd' d6) = d_h d5).
    { unfold hd_put_sync_dSU. rewrite ED6. destruct (is_head ds =? 0); reflexivity. }
    pose proof MC7 as (LA7' & LBL7' & V7 & REL7 & WF7 & _).
    assert (NTHT : nthN slot (d_h Dt) h_empty = e'').
    { unfold Dt. rewrite d_h_sd_hS10, !nthN_nth, set_nthN_set_nth. apply nth_set_nth_same.
      rewrite EHP, (vw_h_len _ WF7). clear - SLT. lia. }
    assert (DI6 : dinv d6).
    { rewrite ED6. unfold ZIF_TICKS_SU in AN6L, AN6H, AN5.
      apply dinv_hookU20; [exact DI5| | clear - AN6L AN6H AN5; lia].
      apply (ids_ok_grantU20 nb (d_blocks d5) (d_alloc_n d5) (d_alloc_n d6));
        [exact (di_ids _ DI5)| clear - AN6L; lia| exact NBR| exact NDN]. }
    assert (DIP : dinv (hd_put_sync_dSU (is_head ds) hd' d6)).
    { unfold hd_put_sync_dSU. destruct (is_head ds =? 0); [exact DI6| apply dinv_sd_tU20; exact DI6]. }
    assert (DIt : dinv Dt).
    { unfold Dt, e''. apply hstore_dinvS10; [exact DIP| reflexivity| unfold K_INF; lia| exact HNR]. }
    assert (HN8 : rw_cells psegsUS m8 (SPD + 128) [C8 (Z_to_bv 64 hnv)]).
    { eapply (rw_cells_presS_keep10 F (winVSU F) m7 m8);
        [exact HN7| exact PR78| unfold SPD; lia| cbn; clear - AAB AB47; unfold SPD, SU_DS_FRAME, SU_TR_FRAME in *; lia|].
      intros a Ha X. unfold winVSU in X. cbn in Ha. clear - Ha X AAB AB47 A16. unfold SPD, SU_V_OFF, SU_DS_FRAME, SU_TR_FRAME in *. lia. }
    assert (HN9 : rw_cells psegsUS m9 (SPD + 128) [C8 (Z_to_bv 64 hnv)]) by exact HN8.
    assert (CA9 : rw_cells psegsUS m9 (pv + 8) [C4 (Z_to_bv 64 (zlength inb - zr_consumed zr))]) by exact AI8.
    assert (CC9 : rw_cells psegsUS m9 (pv + 32) [C4 (Z_to_bv 64 (bnd - zlength (zr_output zr)))]) by exact AO8.
     
    apply PA_fr_lib.implM_prefix'.
    eapply (su20_s5 _ SPD (ac_sp F + SU_V_OFF) pv hnv (zlength inb) bnd (su20_flush (fl8 mod 5)) (bnd - zlength (zr_output zr))
              (zlength inb - zr_consumed zr) (Z_to_bv 64 (zr_rc zr)) y22 m9 FR6 fc8).
    all: try exact Y22.
    all: try exact MI9.
    all: try exact CA9.
    all: try exact CC9.
    all: try (unfold SU_IP_HN_OFF; exact HN9).
    all: try (clear - PVP4; lia).
    all: try (clear - PVT4 AH; lia).
    all: try (clear - OUTR CAPR; pose proof (zlength_nonneg' (zr_output zr)); lia).
    all: try (clear - CAPR; lia).
    all: try (clear - CONR NINR; lia).
    all: try (clear - AL ALO ALS A16 AAB AB47; unfold SPD, SU_V_OFF, SU_TR_FRAME, SU_DS_FRAME, ARM_STACK_SU in *; lia).
    apply evt_done.
     
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_lib.implMD_run_bind _ (fun d0 => (tt, hd_put_sync_dSU (is_head ds) hd' d0)));
      [intros st0; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.hd_put_sync, hd_put_sync_dSU;
       destruct (is_head ds =? 0); first [reflexivity]|].
    cbv beta zeta. cbn [fst snd].
    apply implMD_modify_bindS10. cbv beta. fold e''. fold Dt.
    assert (FR9 : rw_cells psegsUS m9 SPD (CB 248 loc7 :: map C8 sv)).
    { eapply rw_cells_transport; [exact FR8| exact MU9| exact WM9|]. cbn [cells_size csize]. rewrite cs_mapC8_10, LSV. cbn.
      clear - AL ALO ALS A16 AAB AB47. unfold SPD, SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU, SU_TR_FRAME in *. lia. }
    assert (EOBt : d_out_bytes Dt = d_out_bytes d5).
    { unfold Dt, hd_put_sync_dSU. rewrite ED6. destruct (is_head ds =? 0); reflexivity. }
    assert (OBM2 : d_out_bytes Dt + 239 * 9 < 2^63).
    { rewrite EOBt.
      pose proof K34 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & K3O & _).
      pose proof (mf_out_bytes _ _ _ MF2) as OBM. rewrite K5O, KbO, K3O.
      clear - OBM RM3; try unfold ARM_OUT_MAX in *; try unfold ARM_NOTES_MAX in *;
      try unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseM.GZCLOSE_TICKS_S in *;
      try unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpec.GZCLOSE_TICKS_S in *; lia. }
    assert (VDH : forall l D, d_h (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d true l D) = d_h D)
      by (intros l D; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d; destruct (d_terse D); [| match goal with |- context [if ?b then _ else _] => destruct b end]; reflexivity).
    assert (VOBg : forall l D, d_out_bytes (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d true l D) = d_out_bytes D + zlength l)
      by (intros l D; unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d; destruct (d_terse D); [| match goal with |- context [if ?b then _ else _] => destruct b end]; reflexivity).
    assert (FL : forall x : list Z, zlength (firstn 239 x) <= 239)
      by (intros x; unfold zlength; rewrite firstn_length; generalize (Nat.le_min_l 239 (length x));
          generalize (Nat.min 239 (length x)); intros n Hn; lia).
     
    rewrite wbSU_WB_OF10.
    eapply implMD_bind.
    { pose proof (land255_rangeS10 hnv ltac:(clear - HNR; lia)) as WBR.
      eapply (NOTE librep hp LR_FRAME LR_VM TW F SPD Dt st6 m9 c9 ZF_inf_push_wb _ _ SU_FMT_IP_PUSH [] (CB 248 loc7 :: map C8 sv));
        [ exact AOK | exact MC9 | exact FR9
        | cbn [cells_size csize]; rewrite cs_mapC8_10, LSV; clear - A16; unfold SPD, SU_DS_FRAME in *; lia
        | clear - A16; unfold SPD, SU_DS_FRAME in *; lia
        | unfold SPD; lia
        | clear - ALS; unfold SU_VNOTE_DEPTH, ARM_STACK_SU in *; lia
        | cbn [u64s map app]; apply bytes_at_nil; clear - AL ALO ALS A16 AAB AB47; unfold SPD, SU_DS_FRAME, ARM_STACK_SU, SU_TR_FRAME in *; lia
        | vm_compute; reflexivity
        | idtac
        | unfold nl; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Sp.A_ipushL.zline_inf_push;
          clear - WBR FLRG NINR CAPR RCR CONR; unfold WB_OF, WB_BIAS, Z_NO_FLUSH, Z_TREES in *; lia
        | vm_compute; reflexivity
        | apply (push_lineS10_len (WB_OF hnv) (su20_flush (fl8 mod 5)) (zlength inb) bnd (zr_rc zr) (zlength inb - zr_consumed zr))
        | apply (push_lineS10_bytes (WB_OF hnv) (su20_flush (fl8 mod 5)) (zlength inb) bnd (zr_rc zr) (zlength inb - zr_consumed zr))
        | unfold zlength; cbn [length Z.of_nat]; clear - AL ALO ALS A16; unfold SPD, SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU in *; lia
        | clear - OBM2; lia
        | exact FC8 ].
      cbn [args_static_SU arg_static_SU app]; unfold WB_OF, WB_BIAS;
        repeat split; try (clear - WBR FLRG NINR CAPR RCR CONR; unfold Z_NO_FLUSH, Z_TREES in *; lia);
        first [ apply unsigned_lit; clear - WBR FLRG NINR CAPR RCR CONR; unfold Z_NO_FLUSH, Z_TREES in *; lia
              | rewrite Z_to_bv_unsigned; try unfold bv_wrap; change (bv_modulus 64) with (2^64); apply mod64_mod32S10 ]. }
    cbv beta. intros [] d10 st10 ms10 PO10.
    destruct PO10 as (w0a & w1a & w2a & w3a & w4a & w5a & w6a & w7a & w8a & w9a & w10a & w11a & w12a & w13a & w14a
                      & FR10 & fc10 & m10 & -> & FC10 & Ed10
                      & MC10 & FRc10 & PR10 & MU10 & WM10).
    cbn [snd] in Ed10. subst d10. cbn [snd] in MC10.
    rewrite (ret_pc_even SU_IP_RET_NOTE) by (unfold SU_IP_RET_NOTE; cbn; lia).
    fold (push_lineS10 (WB_OF hnv) (su20_flush (fl8 mod 5)) (zlength inb) bnd (zr_rc zr) (zlength inb - zr_consumed zr)) in MC10 |- *.
    set (L1 := push_lineS10 (WB_OF hnv) (su20_flush (fl8 mod 5)) (zlength inb) bnd (zr_rc zr) (zlength inb - zr_consumed zr)) in *.
    assert (LL1 : zlength L1 <= 239)
      by (unfold L1; exact (proj2 (push_lineS10_len (WB_OF hnv) (su20_flush (fl8 mod 5)) (zlength inb) bnd (zr_rc zr) (zlength inb - zr_consumed zr)))).
    

    lazymatch type of MC10 with MemInvSUc _ _ _ _ _ _ ?cc => set (C10 := cc) in * end.
    assert (PW10 : pws C10 = pws c9) by (unfold C10, pws; rewrite ?vnote_vmc_f_hU20; reflexivity).
    clearbody C10.
     
    assert (SO10 : rw_cells psegsUS m10 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]).
    { eapply rw_cells_transport; [eapply rw_cells_transport; [exact CO8| exact MU9| exact WM9|]| exact MU10| exact WM10|];
        cbn; clear - AL ALO ALS A16 AAB AB47; cbv [PDSL_STATICS] in *; unfold SPD, SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU, SU_TR_FRAME in *; lia. }
    pose proof MC10 as (LA10 & LBL10 & V10 & REL10 & WF10 & CH10 & SCR10 & HP10 & C6B10 & LR10 & AEF10 & SO10b & PAY10 & CFG10
                        & IB110 & IB210 & IB310 & ERR10 & UP10 & UR10 & SYS10 & SB10 & MEMI10 & ST10 & AUX10 & GZB10).
    lazymatch type of GZB10 with _ /\ _ => destruct GZB10 as [GZB10 ASTRm10] | _ => idtac end.
    lazymatch goal with |- context [?cp - (?cp - ?x)] => replace (cp - (cp - x)) with x by (clear; lia) end.
    unfold ATOP_MIN, ATOP_MAX in AL, AH.
     
    apply PA_fr_lib.implM_prefix'.
    eapply (su20_s6 _ SPD (ac_sp F + SU_V_OFF) (zr_rc zr) (A2 + 16) (zlength (zr_output zr)) m10 FR10 fc10).
    all: try exact MEMI10.
    all: try (unfold SU_IP_STATICS; exact SO10).
    all: try (clear - Z1 Z4 AH; lia).
     
    assert (OUT8b : bytes_at psegsUS m8 (A2 + 16) (to_bytes (zr_output zr))).
    { pose proof (proj1 (rw_cells_app psegsUS _ _ [_] _) OUT8) as [OC1 _].
      eapply rw_cells_bytes_at in OC1. cbn [cells_bytes cbytes] in OC1. rewrite app_nil_r in OC1. exact OC1. }
    assert (OUT10 : bytes_at psegsUS m10 (A2 + 16) (to_bytes (zr_output zr))).
    { eapply bytes_at_transport; [eapply bytes_at_transport; [exact OUT8b| exact MU9|]| exact MU10|];
        rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.ModelInv.length_to_bytes; cbn;
        clear - Z1 Z2 Z3 Z4 Z5 AH AL ALO ALS A16 OUTR CAPR; unfold zlength in OUTR; unfold SU_V_OFF, SPD, SU_DS_FRAME, ARM_STACK_SU in *; lia. }
     
    apply evt_done.
    eapply implMD_bind.
    { eapply (REP librep hp LR_FRAME LR_VM TW F SPD _ st10 m10 _ (s"inf_push") (zr_output zr) SU_IP_NAME (A2 + 16) (zr_rc zr)
                (CB 248 loc7 :: map C8 sv));
        [ exact AOK | exact MC10 | exact FRc10
        | cbn [cells_size csize]; rewrite cs_mapC8_10, LSV; clear - A16; unfold SPD, SU_DS_FRAME in *; lia
        | clear - A16; unfold SPD, SU_DS_FRAME in *; lia
        | unfold SPD; lia
        | clear - ALS; unfold SU_VNOTE_DEPTH, ARM_STACK_SU in *; lia
        | vm_compute; reflexivity
        | cbn; lia
        | exact RCR
        | exact OUTB
        | unfold u8ro; exact OUT10
        | clear - Z1 Z4 AH; lia
        | clear - Z1 Z2 Z3 Z4 Z5 AH OUTR CAPR; lia
        | rewrite VOBg; clear - OBM2 LL1; lia
        | exact FC10 ]. }
    cbv beta. intros [] d11 st11 ms11 PO11.
    destruct PO11 as (w0b & w1b & w2b & w3b & w4b & w5b & w6b & w7b & w8b & w9b & w10b & w11b & w12b & w13b & w14b
                      & FR11 & fc11 & m11 & -> & FC11 & Ed11
                      & MC11 & FRc11 & PR11 & MU11 & WM11).
    cbn [snd] in Ed11. subst d11. cbn [snd] in MC11.
    rewrite (ret_pc_even SU_IP_RET_REPORT) by (unfold SU_IP_RET_REPORT; cbn; lia).
    lazymatch type of MC11 with MemInvSUc _ _ _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d true ?l2 _) _ _ _ => set (L2 := l2) in * end.
    assert (LL2 : @zlength Z L2 <= 239) by (unfold L2; exact (FL _)).
    lazymatch type of MC11 with MemInvSUc _ _ _ _ _ _ ?cc => set (C11 := cc) in * end.
    assert (PW11 : pws C11 = pws c9) by (rewrite <- PW10; unfold C11, pws; rewrite ?vnote_vmc_f_hU20; reflexivity).
    clearbody C11.
     
    pose proof (CUR_CNT F _ st11 m11 _ slot (zr_strm zr) ist' AOK MC11 SLT ltac:(rewrite !VDH, NTHT; reflexivity)) as CNT11.
    assert (PV11 : forall cc, pws cc = pws c9 -> nthN slot (pws cc) 0 = pv) by (intros cc E; rewrite E; exact PWS9).
    lazymatch type of CNT11 with zs_cntR _ (nthN slot (pws ?cc) 0) _ => rewrite (PV11 cc PW11) in CNT11 end.
    pose proof CNT11 as (TI11 & TO11 & DT11 & AD11 & TIR11 & TOR11 & ADR11 & DTR11).
    pose proof MC11 as (LA11 & LBL11 & V11 & REL11 & WF11 & CH11 & SCR11 & HP11 & C6B11 & LR11 & AEF11 & SO11b & PAY11 & CFG11
                        & IB111 & IB211 & IB311 & ERR11 & UP11 & UR11 & SYS11 & SB11 & MEMI11 & ST11 & AUX11 & GZB11).
    lazymatch type of GZB11 with _ /\ _ => destruct GZB11 as [GZB11 ASTRm11] | _ => idtac end.
     
    apply PA_fr_lib.implM_prefix'.
    eapply (su20_s7 _ SPD (ac_sp F + SU_V_OFF) pv m11 FR11 fc11).
    apply evt_done.
    eapply implMD_bind.
    { eapply (NCNT librep hp LR_FRAME LR_VM TW F SPD _ st11 m11 _ (zr_strm zr) pv (CB 248 loc7 :: map C8 sv));
        [ exact AOK | exact MC11 | exact FRc11
        | cbn [cells_size csize]; rewrite cs_mapC8_10, LSV; clear - A16; unfold SPD, SU_DS_FRAME in *; lia
        | clear - A16; unfold SPD, SU_DS_FRAME in *; lia
        | unfold SPD; lia
        | clear - ALS; unfold SU_VNOTE_DEPTH, ARM_STACK_SU in *; lia
        | exact CNT11
        | exact PAL4
        | clear - PVP4; lia
        | clear - PVT4 ALO; lia
        | rewrite !VOBg; clear - OBM2 LL1 LL2; revert OBM2 LL1 LL2;
          generalize (zlength L1) (zlength L2) (d_out_bytes Dt); intros; lia
        | exact FC11 ]. }
    cbv beta. intros [] d12 st12 ms12 PO12.
    destruct PO12 as (w0c & w1c & w2c & w3c & w4c & w5c & w6c & w7c & w8c & w9c & w10c & w11c & w12c & w13c & w14c
                      & FR12 & fc12 & m12 & -> & FC12 & Ed12
                      & MC12 & FRc12 & PR12 & MU12 & WM12).
    cbn [snd] in Ed12. subst d12. cbn [snd] in MC12.
    rewrite (ret_pc_even SU_IP_RET_CNT) by (unfold SU_IP_RET_CNT; cbn; lia).
    fold (cnt_lineS10 (zs_total_in (zr_strm zr)) (zs_total_out (zr_strm zr)) (zs_adler (zr_strm zr)) (zs_data_type (zr_strm zr))) in MC12 |- *.
    set (L3 := cnt_lineS10 (zs_total_in (zr_strm zr)) (zs_total_out (zr_strm zr)) (zs_adler (zr_strm zr)) (zs_data_type (zr_strm zr))) in *.
    assert (LL3 : zlength L3 <= 239)
      by (unfold L3; exact (proj2 (cnt_lineS10_len (zs_total_in (zr_strm zr)) (zs_total_out (zr_strm zr)) (zs_adler (zr_strm zr)) (zs_data_type (zr_strm zr))))).
    lazymatch type of MC12 with MemInvSUc _ _ _ _ _ _ ?cc => set (C12 := cc) in * end.
    assert (PW12 : pws C12 = pws c9) by (rewrite <- PW11; unfold C12, pws; rewrite ?vnote_vmc_f_hU20; reflexivity).
    clearbody C12.
     
    pose proof MC12 as (LA12 & LBL12 & V12 & REL12 & WF12 & CH12 & SCR12 & HP12 & C6B12 & LR12 & AEF12 & SO12b & PAY12 & CFG12
                        & IB112 & IB212 & IB312 & ERR12 & UP12 & UR12 & SYS12 & SB12 & MEMI12 & ST12 & AUX12 & GZB12).
    lazymatch type of GZB12 with _ /\ _ => destruct GZB12 as [GZB12 ASTRm12] | _ => idtac end.
    destruct (LR_INF_MSG _ _ _ _ _ slot (zr_strm zr) ist' hnv st12 (ac_lb F) LR12 HP12 SLT ltac:(rewrite !VDH, NTHT; reflexivity))
      as (ma & MA12 & MSGC12 & PV8).
    lazymatch type of PV8 with context [nthN slot (pws ?cc) 0] => rewrite (PV11 cc ltac:(first [exact PW12| exact PW11])) in MSGC12, PV8 end.
    apply PA_fr_lib.implM_prefix'.
    eapply (su20_s8 _ SPD (ac_sp F + SU_V_OFF) pv m12 FR12 fc12).
    apply evt_done.
    eapply implMD_bind.
    { eapply (MSG librep hp LR_FRAME LR_VM TW F SPD _ st12 m12 _ (zr_strm zr) pv ma (CB 248 loc7 :: map C8 sv));
        [ exact AOK | exact MC12 | exact FRc12
        | cbn [cells_size csize]; rewrite cs_mapC8_10, LSV; clear - A16; unfold SPD, SU_DS_FRAME in *; lia
        | clear - A16; unfold SPD, SU_DS_FRAME in *; lia
        | unfold SPD; lia
        | clear - ALS; unfold SU_VNOTE_DEPTH, ARM_STACK_SU in *; lia
        | exact MA12
        | unfold wz; exact MSGC12
        | exact PV8
        | clear - PVP4; lia
        | clear - PVT4 ALO; lia
        | rewrite !VOBg; clear - OBM2 LL1 LL2 LL3; revert OBM2 LL1 LL2 LL3;
          generalize (zlength L1) (zlength L2) (zlength L3) (d_out_bytes Dt); intros; lia
        | exact FC12 ]. }
    cbv beta. intros [] d13a st13a ms13a PO13a.
    destruct PO13a as (w0d & w1d & w2d & w3d & w4d & w5d & w6d & w7d & w8d & w9d & w10d & w11d & w12d & w13d & w14d
                      & FR13a & fc13a & m13a & -> & FC13a & Ed13a
                      & MC13a & FRc13a & PR13a & MU13a & WM13a).
    cbn [snd] in Ed13a. subst d13a. cbn [snd] in MC13a.
    rewrite (ret_pc_even SU_IP_RET_NMSG) by (unfold SU_IP_RET_NMSG; cbn; lia).
     
    set (L4 := nm_linePSU (zr_strm zr)) in *.
    assert (LL4 : zlength L4 <= 239) by (unfold L4; exact (nm_linePS_lenS10 (zr_strm zr))).
    lazymatch type of MC13a with MemInvSUc _ _ _ _ _ _ ?cc => set (C13a := cc) in * end.
    assert (PW13a : pws C13a = pws c9) by (rewrite <- PW12; unfold C13a, pws; rewrite ?vnote_vmc_f_hU20; reflexivity).
    clearbody C13a.
    set (D4n := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d true L4 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d true L3
                  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d true L2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d true L1 Dt)))) in *.
    pose proof (rih_lines_okU20 (d_t D4n)) as [RIHF RIHN].
    assert (OB4n : d_out_bytes D4n + 4 * 239 < 2^63).
    { unfold D4n. rewrite !VOBg. clear - OBM2 LL1 LL2 LL3 LL4. revert OBM2 LL1 LL2 LL3 LL4.
      generalize (zlength L1) (zlength L2) (zlength L3) (zlength L4) (d_out_bytes Dt); intros; lia. }
    apply PA_fr_lib.implM_prefix'.
    eapply (su20_s9 _ SPD (ac_sp F + SU_V_OFF) m13a FR13a fc13a).
    apply evt_done.
    eapply implMD_bind.
    { eapply (RIH librep hp LR_FRAME LR_VM LR_RIH TW F SPD _ st13a m13a _ (CB 248 loc7 :: map C8 sv));
        [ exact AOK | exact MC13a | exact FRc13a
        | cbn [cells_size csize]; rewrite cs_mapC8_10, LSV; clear - A16; unfold SPD, SU_DS_FRAME in *; lia
        | clear - A16; unfold SPD, SU_DS_FRAME in *; lia
        | unfold SPD; lia
        | clear - ALS; unfold report_ihdr_siteSU.SU_RIH_DEPTH, SU_VNOTE_DEPTH, ARM_STACK_SU in *; lia
        | exact OB4n
        | exact FC13a ]. }
    cbv beta. intros [] d13 st13 ms13 PO13.
    destruct PO13 as (w0r & w1r & w2r & w3r & w4r & w5r & w6r & w7r & w8r & w9r & w10r & w11r & w12r & w13r & w14r
                      & FR13 & fc13 & m13 & -> & FC13 & Ed13
                      & MC13 & FRc13 & PR13 & MU13 & WM13).
    exact (infpush20_tail_SU F d st s8 s9 s10 s11 sv loc m LOK0 AOK NB0 LSV SPD eq_refl FS LA LBL HP C6B IB1 IB2 IB3 GZB A16 ALO ALS AAB AB47 PKC RM1 RM2 RM3 AL AH ESPD lo1 Elo1 hi1 Ehi1 WDD KDD slot hnv ds d2 st2 m2 pv MF2 PVP SLT HNR C6B2 IB12 IB22 IB32 GZB2 TIN TOUT T3 T4 A2 Y3 Z1 Z2 Z3 Z4 Z5 PVR PNZ ONZ PRA inb d3 m4 c4 MF34 ILEN IBY PR34 LA4 LBL4 HP4 C6B4 P3 EP3 IB14 IB24 IB34 GZB4 PPOS4 PTOP4 G1 G2 G3 G4 G5 Grest K3H PV4 PVP4 PVT4 PAL4 PL4 PCFE4 FEPL4 PLO4 m5 MU5 WM5 u16p Eu16p bnd Ebnd OCV d4 Ed4 KbP KbC KbF KbH KbT KbA KbB KbS KbN KbO KbW KbD KbTE SS4 m6 MU6 WM6 pc6 Epc6 d5 fl8 Efl8 EU5 K5P K5C K5F K5H K5T K5A K5B K5S K5N K5O K5W K5D K5TE SS5 FLR8 FLR7 CAPR NINR sp1 SA St INs PVA PVE Q1 Q2 Q3 Q4 Q5 STI PVS m7 MU7 WM7 PWS6 loc7 Eloc7 TIN4 TOUT4 T34 T44 R143 PC3 MF4' PC4 MF5' AN5 FLRG ist' zr hd' d6 m8 nb RCR ED6 AN6L AN6H NBR e'' eq_refl Dt eq_refl PR78 CONR OUTR OUTB WF8 IB18 IB28 IB38 GZB8 m9 eq_refl c9 eq_refl MU9 WM9 PWS9 EHP NTHT DIt EOBt OBM2 VDH VOBg FL m10 L1 eq_refl PR10 LL1 SO10 WF10 IB110 IB210 IB310 GZB10 OUT10 m11 L2 eq_refl PR11 MU11 WM11 LL2 PV11 TIR11 TOR11 ADR11 DTR11 WF11 IB111 IB211 IB311 GZB11 m12 L3 eq_refl PR12 MU12 WM12 LL3 WF12 IB112 IB212 IB312 GZB12 PV8 st13a m13a L4 eq_refl C13a D4n eq_refl MC13a PR13a MU13a WM13a LL4 PW13a RIHF RIHN OB4n d13 st13 w0r w1r w2r w3r w4r w5r w6r w7r w8r w9r w10r w11r w12r w13r w14r FR13 fc13 m13 FC13 Ed13 MC13 FRc13 PR13 MU13 WM13).
  Qed.
  Theorem infpush20_SU_A : arm_stmtSUx zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 20%N.
  Proof using CUR_CELLS CUR_CNT CUR_FRAME GZS_LE HPUT INFL KEEPC KILL LR_BLKS LR_FA_READY LR_FRAME LR_HP_NZ LR_HP_SOME LR_INF_MSG LR_RIH LR_SLOT_INF LR_VM LR_ZSTRM LR_ZTINV MSG NCNT NOTE REP RIH STAGE TW WANT Z20S.
    unfold arm_stmtSUx.
    intros F d st ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
           AOK [c MI] DI ROOM NB0 LSV SVC LOC -> -> FC FS GZR EK.
    pose proof EK as (_ & _ & LOK0).
    pose proof MI as (LA & LBL & V & REL & WF & CH & SCR & HP & C6B & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR
                      & SYS & SB & MEMI & ST & AUX & GZB).
    lazymatch type of GZB with _ /\ _ => destruct GZB as [GZB ASTRm0] | _ => idtac end.
    pose proof AOK as (A16 & ALO & ALS & AAB & AB47 & INB & PKC).
    pose proof ROOM as (RM1 & RM2 & RM3).
    set (SPD := ac_sp F - SU_DS_FRAME) in *.
    change (dtD_step (zlib_targetSP zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd) 20%N d) with (zstepS 20%N d).
    rewrite Z20S. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_inf_push.
    rewrite <- S10_ENTRY_arm. unfold wz in *.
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
     
    assert (WDD : want_inf_site_stmtOSU.WI_DEPTH_SU GZCLOSE_STACK_SU <= ARM_STACK_SU).
    { pose proof wi_depthSU20 as B1.
      assert (B2 : 20592 <= ARM_STACK_SU) by (apply Z.leb_le; vm_compute; reflexivity).
      lia. }
    assert (KDD : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.keep_siteOSU.KEEP_DEPTH_SU GZCLOSE_STACK_SU <= ARM_STACK_SU).
    { pose proof GZS_LE as G. unfold GzCloseS.GZCLOSE_STACK_S in G.
      assert (B1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.keep_siteOSU.KEEP_DEPTH_SU GZCLOSE_STACK_SU
                   <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.keep_siteOSU.KEEP_DEPTH_SU 20480)
        by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.keep_siteOSU.KEEP_DEPTH_SU, HPUT_DEPTH_SU; lia).
      assert (B2 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.keep_siteOSU.KEEP_DEPTH_SU 20480 <= ARM_STACK_SU)
        by (apply Z.leb_le; vm_compute; reflexivity).
      lia. }
     
    apply PA_fr_lib.implM_prefix'.
    eapply (su20_s0 _ SPD (Z_to_bv 64 w128) m FR fc).
    all: try (unfold SU_IP_HN_OFF; exact FHN8).
    all: try exact MEMI.
    all: try (unfold SPD, SU_DS_FRAME, SU_TR_FRAME, ARM_STACK_SU in *; clear - A16 ALO ALS AAB AB47 AL; lia).
    intros m3 MU3 WM3 MI3 HN3. unfold SU_IP_HN_OFF in MU3, HN3 |- *.
    set (W3 := [(SPD + 128, SPD + 128 + 8)]) in MU3.
    assert (WB3 : PA_fr_lib.wbelow W3 (ac_lo F) (ac_sp F + SU_V_OFF + 648)).
    { subst W3. repeat constructor; cbn; unfold SPD, ARM_STACK_SU, SU_DS_FRAME, SU_V_OFF in *; lia. }
    assert (ST3 : stk psegsUS m3 (ac_lo F) (ac_sp F)).
    { destruct (stk_split psegsUS m (ac_lo F) (SPD + 128) (ac_sp F) ST ltac:(unfold SPD, ARM_STACK_SU, SU_DS_FRAME in *; lia)) as [SL SR].
      destruct (stk_split psegsUS m (SPD + 128) (SPD + 136) (ac_sp F) SR ltac:(unfold SPD, SU_DS_FRAME in *; lia)) as [_ SR2].
      assert (S1 : stk psegsUS m3 (ac_lo F) (SPD + 128)).
      { eapply stk_transport_disjoint; [exact SL| exact MU3| exact WM3|]. subst W3. cbn. lia. }
      assert (S2 : stk psegsUS m3 (SPD + 128) (SPD + 136)).
      { pose proof (stk_of_rw_cells psegsUS m3 _ _ HN3) as X.
        assert (E8 : SPD + 128 + Z.of_nat (cells_size [C8 (Z_to_bv 64 0)]) = SPD + 136) by (cbn; lia).
        rewrite E8 in X. exact X. }
      assert (S3 : stk psegsUS m3 (SPD + 136) (ac_sp F)).
      { eapply stk_transport_disjoint; [exact SR2| exact MU3| exact WM3|]. subst W3. cbn. lia. }
      eapply (stk_merge psegsUS m3 _ (SPD + 128)); [exact S1| |unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *; lia].
      eapply (stk_merge psegsUS m3 _ (SPD + 136)); [exact S2| exact S3| unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *; lia]. }
    assert (V3 : VAT psegsUS m3 (ac_sp F + SU_V_OFF) c).
    { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU3| exact WM3|].
      rewrite vcells_size. subst W3. unfold SPD, SU_V_OFF, SU_DS_FRAME in *. cbn. lia. }
    assert (MC3 : MemInvSUc librep hp F d st m3 c).
    { eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d d st m m3 W3 c c);
        first [ exact AOK | exact MI | exact MU3 | exact WM3 | exact WB3 | exact MI3 | exact ST3 | exact V3 | exact REL | exact WF
              | reflexivity ]. }
    assert (LO3 : rw_cells psegsUS m3 SPD [CB 128 lo1]).
    { eapply rw_cells_transport; [exact FLO| exact MU3| exact WM3|]. subst W3. cbn. lia. }
    assert (HB3 : rw_cells psegsUS m3 (SPD + 136) [CB 112 hi1]).
    { eapply rw_cells_transport; [exact FHB| exact MU3| exact WM3|]. subst W3. cbn. lia. }
    lazymatch type of SVC with rw_cells _ _ ?A _ => assert (SV3 : rw_cells psegsUS m3 A (map C8 sv)) end.
    { eapply rw_cells_transport; [exact SVC| exact MU3| exact WM3|]. subst W3. cbn. unfold SU_DS_SAVES_OFF. lia. }
     
    apply evt_done.
    eapply implMD_bind.
    assert (LOK3 : GzLocaleP.LOCALE_OK psegsUS m3 (Z_to_bv 64 RATP)).
    { eapply LocalePresSU.LOCALE_OK_presSU; [| exact LOK0].
      eapply (presS_store10 F st (LA ++ LBL) m m3 (winArmSU F) (SPD + 128) (SPD + 128 + 8));
        [exact HP| exact AOK| unfold SPD; lia| exact MU3| exact WM3|].
      intros a Ha. right. unfold winDSU, SU_DS_SAVES_OFF. subst SPD. lia. }
    { eapply (WANT KILL HPUT LR_HP_NZ LR_FA_READY F SPD [CB 128 lo1] d st m3 c (SPD + 128)).
      all: first [ exact AOK | exact MC3 | exact LO3 | exact DI | exact FC | exact RM1
                 | (right; split; [unfold SPD, SU_DS_FRAME in *; lia|];
                    split; [unfold SPD, SU_DS_SAVES_OFF, SU_DS_FRAME in *; lia|];
                    split; [cbn [cells_size csize]; lia|];
                    split; [unfold SPD, SU_DS_FRAME in *; clear - A16; lia|];
                    exists (Z_to_bv 64 0); exact HN3)
                 | (cbn [cells_size csize]; unfold SPD, SU_DS_FRAME in *; lia)
                 | (unfold SPD, SU_DS_FRAME; clear - A16; lia)
                 | (unfold SPD; lia)
                 | (clear - ALS WDD; lia)
                 | (unfold want_inf_site_stmtOSU.ZI_TICKS_SU, ARM_TICKS_MAX in *; lia)
                 | (unfold ARM_OUT_MAX, ARM_NOTES_MAX in *; lia)
                 | exact LOK3
                 | (clear - RM2; unfold ARM_TICKS_MAX, GzCloseM.GZCLOSE_TICKS_S in *; lia) ]. }
    cbv beta. intros w d2 st2 ms2 PO2.
    destruct PO2 as (u0 & u1 & u2 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & u3 & u4 & u5 & u6 & FR2 & fc2 & m2 & c2 & pv & -> & FC2 & MC2 & FRM2
                     & PR2 & DI2 & MF2 & HNW & WRES).
    rewrite (ret_pc_even SU_IP_RET_WANT) by (unfold SU_IP_RET_WANT; cbn; lia).
     
    unfold DslPrimD.tget. apply PA_fr_lib.implMD_pure_bind. cbn [fst snd].
    unfold wz in *.
     
    pose proof MC2 as (LA2 & LBL2 & V2 & REL2 & WF2 & CH2 & SCR2 & HP2 & C6B2 & LR2 & AEF2 & SO2 & PAY2 & CFG2 & IB12 & IB22 & IB32 & ERR2
                       & UP2 & UR2 & SYS2 & SB2 & MEMI2 & ST2 & AUX2 & GZB2).
    lazymatch type of GZB2 with _ /\ _ => destruct GZB2 as [GZB2 ASTRm2] | _ => idtac end.
    pose proof SCR2 as (TIN & TOUT & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & SCC & J1 & J2 & J3).
    pose proof (proj1 (rw_cells_app psegsUS _ _ [_] _) SCC) as [SIN SCC2]. cbn [cells_size csize Nat.add] in SCC2.
    pose proof (proj1 (rw_cells_app psegsUS _ _ [_] _) SCC2) as [SOUT _].
    replace (PDSL_STATICS + 8 + Z.of_nat 8) with (PDSL_STATICS + 16) in SOUT by lia.
    clear SCC2.
    assert (IN1L : In (p1, A1, 8208) (ac_lb F ++ LA2 ++ LBL2)).
    { apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; clear; cbn; tauto. }
    assert (IN2L : In (p2, A2, 16400) (ac_lb F ++ LA2 ++ LBL2)).
    { apply in_or_app; right; apply in_or_app; left; rewrite ELA; apply in_or_app; right; clear; cbn; tauto. }
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP2 IN1L) as (Y1 & Y2 & Y3 & Y4 & Y5). cbn in Y1, Y2, Y3, Y4, Y5.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP2 IN2L) as (Z1 & Z2 & Z3 & Z4 & Z5). cbn in Z1, Z2, Z3, Z4, Z5.
    assert (PVR : 0 <= pv < 2^64).
    { destruct w as [[[[slot hnv] z] ds]|]; [destruct WRES as (X & _); lia| rewrite WRES; lia]. }
     
    apply PA_fr_lib.implM_prefix'.
    eapply (su20_s1 _ SPD pv (A1 + 16) (A2 + 16) m2 FR2 fc2).
    all: try exact PVR.
    all: try exact MEMI2.
    all: try (unfold SU_IP_STATICS; exact SIN).
    all: try (unfold SU_IP_STATICS; exact SOUT).
    all: try (clear - Y1 Y4 AH; lia).
    all: try (clear - Z1 Z4 AH; lia).
     
    intros PV0.
    destruct w as [[[[slot hnv] z] ds]|]; [destruct WRES as (X & _); exfalso; clear - X PV0; lia|].
    apply evt_done. cbn beta iota zeta. apply implMD_ret. apply evt_done.
    destruct (HNW ltac:(clear - ALO ALS AL; unfold ARM_STACK_SU in *; lia)) as (wh & HN2 & _).
    assert (HB2 : rw_cells psegsUS m2 (SPD + 136) [CB 112 hi1]).
    { eapply (rw_cells_presS_keep10 F (want_inf_site_stmtOSU.hnWinOSU_i F (SPD + 128)) m3 m2);
        [exact HB3| exact PR2| unfold SPD; lia| cbn; clear - AAB AB47; unfold SPD, SU_DS_FRAME, SU_TR_FRAME in *; lia|].
      intros a Ha [X|[_ X]]; cbn in Ha; unfold winVSU, SPD, SU_V_OFF, SU_DS_FRAME in *; lia. }
    assert (SV2 : rw_cells psegsUS m2 (SPD + SU_DS_SAVES_OFF) (map C8 sv)).
    { eapply (rw_cells_presS_keep10 F (want_inf_site_stmtOSU.hnWinOSU_i F (SPD + 128)) m3 m2);
        [exact SV3| exact PR2| unfold SPD, SU_DS_SAVES_OFF; lia
        | rewrite cs_mapC8_10, LSV; clear - AAB AB47; unfold SPD, SU_DS_SAVES_OFF, SU_DS_FRAME, SU_TR_FRAME in *; lia|].
      intros a Ha [X|[_ X]]; rewrite cs_mapC8_10, LSV in Ha; unfold winVSU, SPD, SU_V_OFF, SU_DS_SAVES_OFF, SU_DS_FRAME in *; lia. }
    assert (LB2 : rw_cells psegsUS m2 SPD ([] ++ [CB 128 lo1; C8 wh; CB 112 hi1] ++ [])).
    { cbn [app]. apply (proj2 (rw_cells_app psegsUS _ _ [_] _)). split; [exact FRM2|]. cbn [cells_size csize].
      replace (SPD + Z.of_nat 128) with (SPD + 128) by lia. apply (proj2 (rw_cells_app psegsUS _ _ [_] _)). split; [exact HN2|].
      cbn [cells_size csize]. replace (SPD + 128 + Z.of_nat 8) with (SPD + 136) by lia. exact HB2. }
    pose proof (rw_cells_merge psegsUS m2 _ [] _ [] LB2) as LB2'. cbn [app cells_size csize Nat.add] in LB2'.
    assert (PRA : presSU F (winArmSU F) m m2).
    { eapply PA_fr_lib.presSU_trans.
      - eapply (presS_store10 F st (LA ++ LBL) m m3 (winArmSU F) (SPD + 128) (SPD + 128 + 8));
          [exact HP| exact AOK| unfold SPD; lia| exact MU3| exact WM3|].
        intros a Ha. right. unfold winDSU, SU_DS_SAVES_OFF. subst SPD. lia.
      - eapply presS_mono10; [| exact PR2]. intros a [X|[_ X]]; [left; exact X| right; unfold winDSU, SU_DS_SAVES_OFF; subst SPD; lia]. }
    assert (AF2 : arm_frame d d2) by (eapply mf_arm_frame; [exact MF2| vm_compute; discriminate]).
    unfold arm_postSU. cbv beta iota.
    exists (Z_to_bv 64 SU_IP_RET_WANT), u0, u1, u2, (Z_to_bv 64 (ac_sp F + SU_V_OFF)), (Z_to_bv 64 pv), q1, q2, q3, q4, q5, q6, q7,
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
    assert (PRA : presSU F (winArmSU F) m m2).
    { eapply PA_fr_lib.presSU_trans.
      - eapply (presS_store10 F st (LA ++ LBL) m m3 (winArmSU F) (SPD + 128) (SPD + 128 + 8));
          [exact HP| exact AOK| unfold SPD; lia| exact MU3| exact WM3|].
        intros a Ha. right. unfold winDSU, SU_DS_SAVES_OFF. subst SPD. lia.
      - eapply presS_mono10; [| exact PR2]. intros a [X|[_ X]]; [left; exact X| right; unfold winDSU, SU_DS_SAVES_OFF; subst SPD; lia]. }
    rewrite TIN, TOUT. cbn [andb negb].
    apply evt_done.
    eapply implMD_bind.
    { eapply (STAGE F d2 st2 m2 c2 SPD (A1 + 16) 0%nat K_ZBUF FR2 fc2).
      all: first [ exact AOK | exact MC2 | exact DI2 | (left; reflexivity) | (right; reflexivity) | lia
                 | (unfold SU_IP_STATICS in *; exact SIN)
                 | (clear - Y1 Y4 AH; lia)
                 | (unfold SPD, SU_DS_FRAME; clear - A16; lia)
                 | (unfold SPD; lia)
                 | (unfold STAGE_DEPTHP, ARM_STACK_SU in *; lia) ]. }
    cbv beta. intros inb d3 st3 ms3 PO3. unfold stageP_postSU in PO3. cbv beta iota in PO3.
    destruct PO3 as (y5 & y6 & y7 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & z28 & z29 & z30 & z31 & m4 & c4 & -> & -> & MC4 & EH4
                     & EA4 & K34 & MF34 & DI4 & ILEN & IBY & INB4 & MU4 & WM4 & PR34).
    rewrite (ret_pc_even SU_IP_RET_STAGE) by (unfold SU_IP_RET_STAGE; cbn; lia).
    change (Z.of_N (scr_cap 0)) with 8192 in ILEN, MU4.
    unfold STAGE_DEPTHP in MU4.
    assert (PWS4 : pws c4 = pws c2) by (unfold pws; rewrite EH4; reflexivity).
     
    destruct (HNW ltac:(clear - ALO ALS AL; unfold ARM_STACK_SU in *; lia)) as (wh & HN2 & WHE). cbv beta iota in WHE. subst wh.
    assert (HB2 : rw_cells psegsUS m2 (SPD + 136) [CB 112 hi1]).
    { eapply (rw_cells_presS_keep10 F (want_inf_site_stmtOSU.hnWinOSU_i F (SPD + 128)) m3 m2);
        [exact HB3| exact PR2| unfold SPD; lia| cbn; clear - AAB AB47; unfold SPD, SU_DS_FRAME, SU_TR_FRAME in *; lia|].
      intros a Ha [X|[_ X]]; cbn in Ha; unfold winVSU, SPD, SU_V_OFF, SU_DS_FRAME in *; lia. }
    assert (SV2 : rw_cells psegsUS m2 (SPD + SU_DS_SAVES_OFF) (map C8 sv)).
    { eapply (rw_cells_presS_keep10 F (want_inf_site_stmtOSU.hnWinOSU_i F (SPD + 128)) m3 m2);
        [exact SV3| exact PR2| unfold SPD, SU_DS_SAVES_OFF; lia
        | rewrite cs_mapC8_10, LSV; clear - AAB AB47; unfold SPD, SU_DS_SAVES_OFF, SU_DS_FRAME, SU_TR_FRAME in *; lia|].
      intros a Ha [X|[_ X]]; rewrite cs_mapC8_10, LSV in Ha; unfold winVSU, SPD, SU_V_OFF, SU_DS_SAVES_OFF, SU_DS_FRAME in *; lia. }
    assert (FLO4 : rw_cells psegsUS m4 SPD [CB 128 lo1]).
    { eapply rw_cells_transport; [exact FRM2| exact MU4| exact WM4|]. cbn.
      clear - Y1 Y2 Y3 Y4 Y5 AH AL ALO ALS A16. unfold SPD, SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU in *. lia. }
    assert (HN4 : rw_cells psegsUS m4 (SPD + 128) [C8 (wz hnv)]).
    { eapply rw_cells_transport; [exact HN2| exact MU4| exact WM4|]. cbn.
      clear - Y1 Y2 Y3 Y4 Y5 AH AL ALO ALS A16. unfold SPD, SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU in *. lia. }
    assert (HB4 : rw_cells psegsUS m4 (SPD + 136) [CB 112 hi1]).
    { eapply rw_cells_transport; [exact HB2| exact MU4| exact WM4|]. cbn.
      clear - Y1 Y2 Y3 Y4 Y5 AH AL ALO ALS A16. unfold SPD, SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU in *. lia. }
    assert (SV4 : rw_cells psegsUS m4 (SPD + SU_DS_SAVES_OFF) (map C8 sv)).
    { eapply rw_cells_transport; [exact SV2| exact MU4| exact WM4|]. cbn. rewrite cs_mapC8_10, LSV.
      clear - Y1 Y2 Y3 Y4 Y5 AH AL ALO ALS A16 AAB AB47. unfold SPD, SU_V_OFF, SU_DS_FRAME, SU_DS_SAVES_OFF, ARM_STACK_SU, SU_TR_FRAME in *. lia. }
    unfold ATOP_MIN, ATOP_MAX in AL, AH.
     
    pose proof MC4 as (LA4 & LBL4 & V4 & REL4 & WF4 & CH4 & SCR4 & HP4 & C6B4 & LR4 & AEF4 & SO4 & PAY4 & CFG4 & IB14 & IB24 & IB34 & ERR4
                       & UP4 & UR4 & SYS4 & SB4 & MEMI4 & ST4 & AUX4 & GZB4).
    lazymatch type of GZB4 with _ /\ _ => destruct GZB4 as [GZB4 ASTRm4] | _ => idtac end.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_lib.u8_pre_ofA hp F d3 st2 m4 c4 LA4 LBL4 AOK V4 REL4 WF4 CH4 HP4 IB14 IB24 IB34) as (WFC4 & PRE4 & PPOS4 & PTOP4).
    pose proof REL4 as (G1 & G2 & G3 & G4 & G5 & Grest).
    

    pose proof K34 as (_ & _ & _ & K3H & _).
    assert (HPS4 : h_p (nthN slot (d_h d3) h_empty) = Some (ZO_inf z ds)) by (rewrite K3H, SLOT; reflexivity).
    assert (PV4 : nthN slot (pws c4) 0 = pv) by (rewrite PWS4; exact PWS).
    destruct (CUR_CELLS F d3 st2 m4 c4 slot z ds AOK MC4 SLT HPS4) as (PVP4 & PVT4 & ni & ai & no & ao & CUR4).
    assert (PAL4 : nthN slot (pws c4) 0 mod 8 = 0).
    { destruct (LR_ZSTRM m4 d3 (pws c4) LA4 LBL4 slot (ZO_inf z ds) LR4 SLT HPS4 ltac:(right; eauto)) as (p0 & A0 & t0' & IN0 & PA0 & _).
      assert (IN0' : In (p0, A0, t0') (ac_lb F ++ LA4 ++ LBL4)).
      { apply in_or_app; right; apply in_or_app; left; apply in_lib_arena10; exact IN0. }
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP4 IN0') as (B1 & B2 & B3 & B4 & B5). cbn in B1, B2, B3, B4, B5.
      rewrite PA0. clear - B1 B2 B3 B4 B5. Z.div_mod_to_equations. lia. }
    rewrite PV4 in PVP4, PVT4, CUR4, PAL4.
    pose proof PRE4 as (_ & _ & _ & _ & PL4 & PCFE4 & FEPL4 & _ & _).
    assert (PLO4 : mv_prog c4 + mv_prog_len c4 <= ac_lo F).
    { rewrite <- PL4, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.ModelInv.length_to_bytes, G1. clear - PTOP4 ALO. unfold zlength in PTOP4. lia. }
    destruct (stk_split psegsUS m4 (ac_lo F) SPD (ac_sp F) ST4 ltac:(unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *; lia)) as [STL4 STH4].
    apply PA_fr_lib.implM_prefix'.
    eapply (su20_s2 _ SPD (Z_to_bv 64 (zlength inb)) m4 FR2 fc2).
    eapply evt_cut; [eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.U_u16_SU_proof.U_dsl_bounded_SU_proof
                               SPD (ac_sp F + SU_V_OFF) c4 (to_bytes (d_prog d3)) 16384 (ac_lo F) m4);
                     [ exact V4| rewrite G1; unfold u8ro; exact PAY4| exact MEMI4| exact PRE4| lia| exact STL4
                     | unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *; lia| unfold SPD, SU_V_OFF, SU_DS_FRAME in *; lia| exact PLO4]|].
    cbv beta. intros ms5 (z1 & w11 & w12 & w13 & w14 & w15 & m5 & -> & MU5 & WM5 & MI5 & V5 & PB5 & STL5).
    rewrite (ret_pc_even SU_IP_RET_BND) by (unfold SU_IP_RET_BND; cbn; lia).
    set (P3 := to_bytes (d_prog d3)) in *.
    set (u16p := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_u16.u16_pc c4 P3) in *.
    set (bnd := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_bounded.bounded_val c4 P3 16384) in *.
     
    apply evt_done.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_lib.implMD_run_bind _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD.A26D.boundedD SC_OUT));
      [intros st0; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD.A26D.dsl_bounded_run|].
    cbv beta zeta.
    lazymatch goal with |- context [bindD (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_choice 5) ?K] => set (KC := K) end.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.A26_sim.bounded_sim hp (ac_pay F) (ac_cfg F) SC_OUT d3 c4 REL4 WF4) as (OCV & RELb & WFb & Kb).
    change (Z.of_N SC_OUT) with 16384 in OCV. fold P3 in OCV, RELb. fold u16p in RELb. fold bnd in OCV.
    set (d4 := snd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD.A26D.boundedD SC_OUT d3)) in *.
    pose proof Kb as (KbP & KbC & KbF & KbH & KbT & KbA & KbB & KbS & KbN & KbO & KbW & KbD & KbTE).
    assert (ST5 : stk psegsUS m5 (ac_lo F) (ac_sp F)).
    { eapply (stk_merge psegsUS m5 _ SPD); [exact STL5| | unfold SPD, SU_DS_FRAME, ARM_STACK_SU in *; lia].
      eapply stk_transport_disjoint; [exact STH4| exact MU5| exact WM5|]. cbn. unfold SPD, SU_V_OFF, SU_DS_FRAME in *. lia. }
    pose proof (prstep_steps10 _ _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.A26_model.boundedD_prstep SC_OUT d3)) as SS4. fold d4 in SS4.
    assert (MC5 : MemInvSUc librep hp F d4 st2 m5 (set_pc c4 u16p)).
    { eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d3 d4 st2 m4 m5
                [(ac_sp F + SU_V_OFF + 16, ac_sp F + SU_V_OFF + 24); (SPD - 32, SPD)] c4 (set_pc c4 u16p));
        first [ exact AOK | exact MC4 | exact MU5 | exact WM5 | exact MI5 | exact ST5 | exact V5 | exact RELb | exact WFb | exact SS4
              | (destruct c4; reflexivity)
              | assumption
              | (repeat constructor; cbn; unfold SPD, SU_V_OFF, ARM_STACK_SU, SU_DS_FRAME in *; lia) ]. }
     
    apply PA_fr_lib.implM_prefix'.
    eapply (su20_s3 _ SPD (Z_to_bv 64 bnd) m5 FR2 fc2).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_u16.u16_pre_next _ _ _ PRE4) as PRE5. fold P3 in PRE5. fold u16p in PRE5.
    eapply evt_cut; [eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.dsl_u8_spec (ac_sp F + SU_V_OFF) (set_pc c4 u16p) P3 m5);
                     [exact V5| rewrite set_pc_prog10; exact PB5| exact MI5| exact PRE5]|].
    cbv beta. intros ms6 (y11 & y12 & y13 & m6 & -> & MU6 & WM6 & MI6 & V6 & PB6).
    rewrite (ret_pc_even SU_IP_RET_U8) by (unfold SU_IP_RET_U8; cbn; lia).
     
    apply evt_done.
    eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_lib.implMD_run_bind _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD.A26D.choiceD 5));
      [intros st0; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD.A26D.dsl_choice_run|].
    cbv beta zeta.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD.A26D.choiceD.
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD.A26D.u8D d4) as [bch d5] eqn:EU5. cbn [fst snd N.eqb].
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.u8_sim hp (ac_pay F) (ac_cfg F) d4 (set_pc c4 u16p) RELb WFb) as S5. rewrite EU5 in S5. cbn [fst snd] in S5.
    destruct S5 as (BV & REL5 & WF5 & K45).
    rewrite KbP in BV. fold P3 in BV. subst bch.
    set (pc6 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_pc (set_pc c4 u16p)) in *.
    set (fl8 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_val (set_pc c4 u16p) P3) in *.
    rewrite set_pc_set_pcS10 in REL5, V6.
    pose proof K45 as (K5P & K5C & K5F & K5H & K5T & K5A & K5B & K5S & K5N & K5O & K5W & K5D & K5TE).
    assert (ST6 : stk psegsUS m6 (ac_lo F) (ac_sp F)).
    { eapply stk_transport_disjoint; [exact ST5| exact MU6| exact WM6|]. cbn. unfold SU_V_OFF in *. lia. }
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.u8D_prstep d4) as PS45. rewrite EU5 in PS45. cbn [snd] in PS45.
    pose proof (prstep_steps10 _ _ PS45) as SS5.
    assert (MC6 : MemInvSUc librep hp F d5 st2 m6 (set_pc c4 pc6)).
    { eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d4 d5 st2 m5 m6
                [(ac_sp F + SU_V_OFF + 16, ac_sp F + SU_V_OFF + 24)] (set_pc c4 u16p) (set_pc c4 pc6));
        first [ exact AOK | exact MC5 | exact MU6 | exact WM6 | exact MI6 | exact ST6 | exact V6 | exact REL5 | exact WF5 | exact SS5
              | (destruct c4; reflexivity)
              | assumption
              | (repeat constructor; cbn; unfold SU_V_OFF, ARM_STACK_SU, SU_DS_FRAME in *; lia) ]. }
     
    assert (MU56 : munch [(ac_sp F + SU_V_OFF + 16, ac_sp F + SU_V_OFF + 24); (SPD - 32, SPD)] m5 m6).
    { eapply munch_weaken; [| exact MU6]. unfold sub_fp. cbn [outside]. intros x Hx. clear - Hx. tauto. }
    assert (MU46 : munch [(ac_sp F + SU_V_OFF + 16, ac_sp F + SU_V_OFF + 24); (SPD - 32, SPD)] m4 m6)
      by (eapply munch_trans; [exact MU5| exact MU56]).
    assert (WM46 : wmono psegsUS m4 m6) by (eapply wmono_trans; [exact WM5| exact WM6]).
    unfold zs_curwR in CUR4. destruct CUR4 as (CN4 & CA4 & CO4 & CC4).
    change AddrUS.o_z_stream__next_in with 0 in CN4. rewrite Z.add_0_r in CN4.
    change AddrUS.o_z_stream__avail_in with 8 in CA4.
    change AddrUS.o_z_stream__next_out with 24 in CO4.
    change AddrUS.o_z_stream__avail_out with 32 in CC4.
    assert (CN6 : rw_cells psegsUS m6 pv [C8 ni]).
    { eapply rw_cells_transport; [exact CN4| exact MU46| exact WM46|]. cbn.
      clear - PVT4 AL ALO ALS A16. unfold SU_V_OFF, SPD, SU_DS_FRAME, ARM_STACK_SU in *. lia. }
    assert (CA6 : rw_cells psegsUS m6 (pv + 8) [C4 ai]).
    { eapply rw_cells_transport; [exact CA4| exact MU46| exact WM46|]. cbn.
      clear - PVT4 AL ALO ALS A16. unfold SU_V_OFF, SPD, SU_DS_FRAME, ARM_STACK_SU in *. lia. }
    assert (CO6 : rw_cells psegsUS m6 (pv + 24) [C8 no]).
    { eapply rw_cells_transport; [exact CO4| exact MU46| exact WM46|]. cbn.
      clear - PVT4 AL ALO ALS A16. unfold SU_V_OFF, SPD, SU_DS_FRAME, ARM_STACK_SU in *. lia. }
    assert (CC6 : rw_cells psegsUS m6 (pv + 32) [C4 ao]).
    { eapply rw_cells_transport; [exact CC4| exact MU46| exact WM46|]. cbn.
      clear - PVT4 AL ALO ALS A16. unfold SU_V_OFF, SPD, SU_DS_FRAME, ARM_STACK_SU in *. lia. }
     
    assert (SIN6 : rw_cells psegsUS m6 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16))]).
    { eapply rw_cells_transport; [eapply rw_cells_transport; [exact SIN| exact MU4| exact WM4|]| exact MU46| exact WM46|].
      all: cbn; clear - Y1 Y2 Y3 Y4 Y5 AH AL ALO ALS A16 PVT4; unfold PDSL_STATICS, SU_V_OFF, SPD, SU_DS_FRAME, ARM_STACK_SU in *.
      all: lia. }
    assert (SOUT6 : rw_cells psegsUS m6 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]).
    { eapply rw_cells_transport; [eapply rw_cells_transport; [exact SOUT| exact MU4| exact WM4|]| exact MU46| exact WM46|].
      all: cbn; clear - Y1 Y2 Y3 Y4 Y5 Z1 Z2 Z3 Z4 Z5 AH AL ALO ALS A16 PVT4; unfold PDSL_STATICS, SU_V_OFF, SPD, SU_DS_FRAME, ARM_STACK_SU in *.
      all: lia. }
     
    assert (FLR8 : 0 <= fl8 < 256) by (apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_val_range).
    assert (FLR7 : 0 <= fl8 mod 5 < 5) by (apply Z.mod_pos_bound; lia).
    assert (CAPR : 0 <= bnd <= 16384).
    { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_bounded.bounded_val_range c4 P3 16384 ltac:(lia) PCFE4) as (B1 & B2 & B3). fold bnd in B1. lia. }
    assert (NINR : 0 <= zlength inb <= 8192) by (pose proof (zlength_nonneg' inb); lia).
     
    destruct (LR_ZSTRM m4 d3 (pws c4) LA4 LBL4 slot (ZO_inf z ds) LR4 SLT HPS4 ltac:(right; eauto)) as (sp1 & SA & St & INs & PVA & PVE).
    rewrite PV4 in PVA, PVE.
    assert (INsL : In (sp1, SA, St) (ac_lb F ++ LA4 ++ LBL4)).
    { apply in_or_app; right; apply in_or_app; left. apply in_lib_arena10. exact INs. }
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP4 INsL) as (Q1 & Q2 & Q3 & Q4 & Q5). cbn in Q1, Q2, Q3, Q4, Q5.
    assert (STI : AddrUS.img_lo <= SU_IP_STATICS /\ SU_IP_STATICS + 88 <= AddrUS.img_hi).
    { unfold SU_IP_STATICS. split; apply Z.leb_le; vm_compute; reflexivity. }
    assert (PVS : pv + 40 <= SU_IP_STATICS \/ SU_IP_STATICS + 88 <= pv) by (clear - Q5 PVA PVE STI; lia).
    apply PA_fr_lib.implM_prefix'.
    eapply (su20_s4 _ SPD pv (zlength inb) bnd fl8 (A1 + 16) (A2 + 16) ni ai no ao m6 FR2 fc2).
    all: try exact PVS.
    all: try exact MI6.
    all: try exact FLR8.
    all: try exact PAL4.
    all: try exact CN6.
    all: try exact CA6.
    all: try exact CO6.
    all: try exact CC6.
    all: try (unfold SU_IP_STATICS; exact SIN6).
    all: try (unfold SU_IP_STATICS; exact SOUT6).
    all: try (clear - PVP4; lia).
    all: try (clear - PVT4 AH; lia).
    all: try (clear - CAPR; lia).
    all: try (clear - NINR; lia).
    all: try (clear - Y1 Y4 AH; lia).
    all: try (clear - Z1 Z4 AH; lia).
    intros m7 y12' y13' y22 MU7 WM7 MI7 CN7 CA7 CO7 CC7 Y22.
     
    assert (PWS6 : nthN slot (pws (set_pc c4 pc6)) 0 = pv) by (destruct c4; exact PV4).
    assert (HPS5 : h_p (nthN slot (d_h d5) h_empty) = Some (ZO_inf z ds)) by (rewrite K5H, KbH; exact HPS4).
    assert (MC7 : MemInvSUc librep hp F d5 st2 m7 (set_pc c4 pc6)).
    { eapply (CUR_FRAME F d5 st2 m6 m7 (set_pc c4 pc6) slot z ds
                (Z_to_bv 64 (A1 + 16)) (Z_to_bv 64 (zlength inb)) (Z_to_bv 64 (A2 + 16)) (Z_to_bv 64 bnd)
                AOK MC6 SLT HPS5); [| exact WM7| exact MI7|].
      - rewrite PWS6. unfold cur_ivlsR. eapply munch_weaken; [| exact MU7]. unfold sub_fp. cbn [outside].
        change AddrUS.o_z_stream__next_in with 0. change AddrUS.o_z_stream__avail_in with 8.
        change AddrUS.o_z_stream__next_out with 24. change AddrUS.o_z_stream__avail_out with 32.
        intros x Hx. clear - Hx. lia.
      - rewrite PWS6. unfold zs_curwR.
        change AddrUS.o_z_stream__next_in with 0. change AddrUS.o_z_stream__avail_in with 8.
        change AddrUS.o_z_stream__next_out with 24. change AddrUS.o_z_stream__avail_out with 32.
        rewrite Z.add_0_r. split; [exact CN7| split; [exact CA7| split; [exact CO7| exact CC7]]]. }
     
    assert (FLO7 : rw_cells psegsUS m7 SPD [CB 128 lo1]).
    { eapply rw_cells_transport; [eapply rw_cells_transport; [exact FLO4| exact MU46| exact WM46|]| exact MU7| exact WM7|];
        cbn; clear - PVT4 AL ALO ALS A16; unfold SU_V_OFF, SPD, SU_DS_FRAME, ARM_STACK_SU in *; lia. }
    assert (HN7 : rw_cells psegsUS m7 (SPD + 128) [C8 (wz hnv)]).
    { eapply rw_cells_transport; [eapply rw_cells_transport; [exact HN4| exact MU46| exact WM46|]| exact MU7| exact WM7|];
        cbn; clear - PVT4 AL ALO ALS A16; unfold SU_V_OFF, SPD, SU_DS_FRAME, ARM_STACK_SU in *; lia. }
    assert (HB7 : rw_cells psegsUS m7 (SPD + 136) [CB 112 hi1]).
    { eapply rw_cells_transport; [eapply rw_cells_transport; [exact HB4| exact MU46| exact WM46|]| exact MU7| exact WM7|];
        cbn; clear - PVT4 AL ALO ALS A16; unfold SU_V_OFF, SPD, SU_DS_FRAME, ARM_STACK_SU in *; lia. }
    assert (SV7 : rw_cells psegsUS m7 (SPD + SU_DS_SAVES_OFF) (map C8 sv)).
    { eapply rw_cells_transport; [eapply rw_cells_transport; [exact SV4| exact MU46| exact WM46|]| exact MU7| exact WM7|];
        cbn; rewrite ?cs_mapC8_10, ?LSV; clear - PVT4 AL ALO ALS A16 AAB AB47;
        unfold SU_V_OFF, SPD, SU_DS_FRAME, SU_DS_SAVES_OFF, ARM_STACK_SU, SU_TR_FRAME in *; lia. }
    assert (SIN7 : rw_cells psegsUS m7 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16))]).
    { eapply rw_cells_transport; [exact SIN6| exact MU7| exact WM7|]. cbn. clear - PVS. unfold SU_IP_STATICS, PDSL_STATICS in *. lia. }
    assert (SOUT7 : rw_cells psegsUS m7 (PDSL_STATICS + 16) [C8 (Z_to_bv 64 (A2 + 16))]).
    { eapply rw_cells_transport; [exact SOUT6| exact MU7| exact WM7|]. cbn. clear - PVS. unfold SU_IP_STATICS, PDSL_STATICS in *. lia. }
     
    assert (LB7 : rw_cells psegsUS m7 SPD ([] ++ [CB 128 lo1; C8 (wz hnv); CB 112 hi1] ++ [])).
    { cbn [app]. apply (proj2 (rw_cells_app psegsUS _ _ [_] _)). split; [exact FLO7|]. cbn [cells_size csize].
      replace (SPD + Z.of_nat 128) with (SPD + 128) by lia. apply (proj2 (rw_cells_app psegsUS _ _ [_] _)). split; [exact HN7|].
      cbn [cells_size csize]. replace (SPD + 128 + Z.of_nat 8) with (SPD + 136) by lia. exact HB7. }
    pose proof (rw_cells_merge psegsUS m7 _ [] _ [] LB7) as LB7'. cbn [app cells_size csize Nat.add] in LB7'.
    set (loc7 := cells_bytes [CB 128 lo1; C8 (wz hnv); CB 112 hi1]) in LB7'.
    assert (FR7 : rw_cells psegsUS m7 SPD (CB 248 loc7 :: map C8 sv)).
    { change (CB 248 loc7 :: map C8 sv) with ([CB 248 loc7] ++ map C8 sv).
      apply (proj2 (rw_cells_app psegsUS _ _ [_] _)). split; [exact LB7'|]. cbn [cells_size csize].
      change (Z.of_nat 248) with SU_DS_SAVES_OFF. exact SV7. }
     
    pose proof SCR4 as (TIN4 & TOUT4 & T34 & T44 & LA04 & p14 & p24 & p34 & p44 & A14 & A24 & A34 & A44 & j14 & j24 & j34
                        & ELA4 & SCC4 & J14 & J24 & J34).
    pose proof (proj1 (rw_cells_app psegsUS _ _ [_] _) SCC4) as [SI4' _].
    assert (SIN4 : rw_cells psegsUS m4 (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16))]).
    { eapply rw_cells_transport; [exact SIN| exact MU4| exact WM4|].
      cbn; clear - Y1 Y2 Y3 Y4 Y5 AH AL ALO ALS A16 PVT4; unfold PDSL_STATICS, SU_V_OFF, SPD, SU_DS_FRAME, ARM_STACK_SU in *; lia. }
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
    assert (INB7 : bytes_at psegsUS m7 (A1 + 16) (to_bytes inb)).
    { eapply bytes_at_transport; [eapply bytes_at_transport; [exact INB4| exact MU46|]| exact MU7|];
        rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.ModelInv.length_to_bytes; cbn.
      - clear - Y1 Y2 Y3 Y4 Y5 AH AL ALO ALS A16 NINR. unfold zlength in NINR. unfold SU_V_OFF, SPD, SU_DS_FRAME, ARM_STACK_SU in *. lia.
      - clear - SEPI PVA PVE NINR. unfold zlength in NINR. lia. }
     
    apply evt_done.
    unfold KC. cbv beta.
    apply implMD_hd_getS10. cbv beta.
    rewrite OCV.
    rewrite (inf_flushes_mod5S20 fl8 FLR8).
     
    assert (PC3 : d_pc d3 <= d_fe d3) by (clear - MF34; pose proof (mf_pc _ _ _ MF34); pose proof (mf_fe _ _ _ MF34); lia).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.A26_model.boundedD_prstep SC_OUT d3) as PS34. fold d4 in PS34.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.prstep_dinv _ _ PS34 PC3 DI4) as DI4'.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.prstep_mf _ _ PS34 PC3) as MF4'.
    assert (PC4 : d_pc d4 <= d_fe d4) by (clear - MF4' PC3; pose proof (mf_pc _ _ _ MF4'); pose proof (mf_fe _ _ _ MF4'); lia).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.prstep_dinv _ _ PS45 PC4 DI4') as DI5.
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.prstep_mf _ _ PS45 PC4) as MF5'.
     
    assert (SLOT5 : nthN slot (d_h d5) h_empty = {| h_kind := K_INF; h_p := Some (ZO_inf z ds); h_n := hnv |})
      by (rewrite K5H, KbH, K3H; exact SLOT).
    assert (AN5 : d_alloc_n d5 + ZIF_TICKS_SU < 2^31).
    { pose proof (mf_alloc_n _ _ _ MF2) as N2. pose proof (mf_alloc_n _ _ _ MF34) as N3.
      pose proof (mf_alloc_n _ _ _ MF4') as N4. pose proof (mf_alloc_n _ _ _ MF5') as N5.
      unfold ZIF_TICKS_SU. clear - N2 N3 N4 N5 RM2; unfold ARM_TICKS_MAX in *;
      try unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseM.GZCLOSE_TICKS_S in *;
      try unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpec.GZCLOSE_TICKS_S in *; lia. }
    assert (FLRG : Z_NO_FLUSH <= su20_flush (fl8 mod 5) <= Z_TREES) by (apply su20_flush_range; exact FLR8).
    replace (Z_to_bv 64 pv) with (Z_to_bv 64 (nthN slot (pws (set_pc c4 pc6)) 0)) by (rewrite PWS6; reflexivity).
    eapply implMD_bind.
    { eapply (INFL F SPD d5 st2 m7 (set_pc c4 pc6) slot hnv z ds (A1 + 16) (A2 + 16) bnd (su20_flush (fl8 mod 5)) inb
                (CB 248 loc7 :: map C8 sv)).
      1: (exact LR_SLOT_INF).
      1: (exact LR_BLKS).
      1: (exact LR_ZTINV).
      1: (exact LR_HP_SOME).
      1: (exact LR_HP_NZ).
      1: (exact LR_ZSTRM).
      1: (exact AOK).
      1: (exact MC7).
      1: (exact DI5).
      1: (exact FR7).
      1: (cbn [cells_size csize]; rewrite cs_mapC8_10, LSV; clear - A16 ESPD; unfold SPD, SU_DS_FRAME in *; lia).
      1: (clear - A16; unfold SPD, SU_DS_FRAME in *; lia).
      1: (clear - ILEN; lia).
      1: (clear - ALS; unfold INFL_DEPTH_SU, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZiStmtDU.ZI_STACK_U, ARM_STACK_SU in *; lia).
      1: (exact SLT).
      1: (exact SLOT5).
      1: (exact SIN7).
      1: (exact INB7).
      1: (exact IBY).
      1: (clear - ILEN; lia).
      1: (exact SOUT7).
      1: (clear - Z1 Z4 AH; lia).
      1: (clear - CAPR; lia).
      1: (rewrite PWS6, Z.add_0_r; exact CN7).
      1: (rewrite PWS6; exact CA7).
      1: (rewrite PWS6; exact CO7).
      1: (rewrite PWS6; exact CC7).
      1: (exact FLRG).
      1: (exact AN5).
      1: (vm_compute; reflexivity).
      1: (exact FC2). }
    cbv beta. intros r d6 st6 ms8 PO8.
    destruct r as [[ist' zr] hd']. cbv beta iota in PO8.
    destruct PO8 as (t0'' & t1'' & t2'' & a1'' & a2'' & a3'' & a4'' & a5'' & a6'' & a7'' & t3'' & t4'' & t5'' & t6'' & FR6 & fc8 & m8 & nb
                     & junk' & -> & FC8 & RCR & ED6 & [AN6L AN6H] & NBR & NDN & MC8 & FR8 & PR78 & CO8 & CONR & OUTR & OUTB
                     & NI8 & AI8 & NO8 & AO8 & OUT8).
    lazymatch type of FS with _ -> _ /\ _ => pose proof (fun h => proj1 (FS h)) as FSn | _ => pose proof FS as FSn end.
    exact (infpush20_mid_SU F d st s4 s8 s9 s10 s11 sv loc m LOK0 AOK NB0 LSV SPD eq_refl FSn LA LBL HP C6B IB1 IB2 IB3 GZB A16 ALO ALS AAB AB47 PKC RM1 RM2 RM3 AL AH ESPD lo1 eq_refl hi1 eq_refl WDD KDD slot hnv ds d2 st2 m2 pv MF2 PVP SLT HNR C6B2 IB12 IB22 IB32 GZB2 TIN TOUT T3 T4 A1 A2 Y1 Y2 Y3 Y4 Y5 Z1 Z2 Z3 Z4 Z5 PVR PNZ INZ ONZ PRA inb d3 m4 c4 K34 MF34 ILEN IBY PR34 LA4 LBL4 HP4 C6B4 P3 eq_refl IB14 IB24 IB34 GZB4 PPOS4 PTOP4 G1 G2 G3 G4 G5 Grest K3H PV4 PVP4 PVT4 PAL4 PL4 PCFE4 FEPL4 PLO4 m5 MU5 WM5 u16p eq_refl bnd eq_refl OCV d4 eq_refl KbP KbC KbF KbH KbT KbA KbB KbS KbN KbO KbW KbD KbTE SS4 m6 MU6 WM6 pc6 eq_refl d5 fl8 eq_refl EU5 K5P K5C K5F K5H K5T K5A K5B K5S K5N K5O K5W K5D K5TE SS5 FLR8 FLR7 CAPR NINR sp1 SA St INs PVA PVE Q1 Q2 Q3 Q4 Q5 STI PVS m7 y22 MU7 WM7 Y22 PWS6 MC7 HN7 loc7 eq_refl TIN4 TOUT4 T34 T44 R142 R141 R143 EA1 R145 R144 SEPI PC3 MF4' PC4 DI5 MF5' AN5 FLRG ist' zr hd' d6 st6 t0'' t1'' t2'' a1'' a2'' a3'' a4'' a5'' a6'' a7'' t3'' t4'' t5'' t6'' FR6 fc8 m8 nb junk' FC8 RCR ED6 AN6L AN6H NBR NDN MC8 FR8 PR78 CO8 CONR OUTR OUTB NI8 AI8 NO8 AO8 OUT8).
  Qed.
  Theorem SU_A20_proof : SU_A20.SU_A20_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof using BK20S BKK20S CUR_CELLS CUR_CNT CUR_FRAME GZS_LE HPUT INFL KEEPC KILL LR_BLKS LR_FA_READY LR_FRAME LR_HP_NZ LR_HP_SOME LR_INF_MSG LR_RIH LR_SLOT_INF LR_VM LR_ZSTRM LR_ZTINV MSG NCNT NOTE REP RIH STAGE TW WANT Z20S. exact (SU_A20_of_core infpush20_SU_A). Qed.
End Arm20SU.
