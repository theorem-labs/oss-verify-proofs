(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipQuery Require InspectUbsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require PA_fr_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmCells VmRep DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require BudLift BlkLift LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP ExitKitUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzLocaleP GzInHeapS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap GzSetparamsRun GzRunFacts GzWriteRun ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzSetparamsM GzBufferS GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSExitP ZliftSRefileP SysCellsP GzStateP GzCallP GzBufferStmtP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzBufferLawsS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Step Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipBuffer Require BufferUbsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RDriver_kit GzqStmtSU GzBufferSU GzReadFrameHU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzqRepCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzqLeaf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzCfgArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzErrorS StrError.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCloseS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzSetparamsSU GzCallConcU GzRepsC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzArmCallSU GzArmCallSUf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_A37_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A37_note.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require HStoreKitSU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.      
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require hget0_siteSU u8_pre_ofA_r2 u8_pre_ofA_r2_proof minvc_reframe_hSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require note_siteGSU towrite_proof_r2_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_A37.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRdErrno.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).


Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).


Lemma S37_ENTRY_arm : SU_ARM_ENTRY 37 = S37_ENTRY.
Proof. vm_compute. reflexivity. Qed.



Lemma tbl37_cellU : forall m sel, mem_inv psegsUS m -> 0 <= sel < 21 ->
  ro_cells psegsUS m (S37_TAB + 4 * sel) [C4 (Z_to_bv 64 (nthN (Z.to_N sel) GzCfgArmsS.GZ_BUFFER_SIZES 0))].
Proof.
  intros m sel MI R. unfold S37_TAB.
  assert (E : sel = 0 \/ sel = 1 \/ sel = 2 \/ sel = 3 \/ sel = 4 \/ sel = 5 \/ sel = 6 \/ sel = 7 \/ sel = 8 \/ sel = 9 \/
              sel = 10 \/ sel = 11 \/ sel = 12 \/ sel = 13 \/ sel = 14 \/ sel = 15 \/ sel = 16 \/ sel = 17 \/ sel = 18 \/
              sel = 19 \/ sel = 20) by lia.
  repeat destruct E as [-> | E]; try (subst sel);
    (split; [cbn; repeat split; try reflexivity; try exact I; try lia
            | cbn [cells_bytes cbytes]; rewrite ?app_nil_r;
              apply ro_bytes_at; [exact MI | lia | vm_compute; congruence | apply ro_bytes_b_sound; vm_compute; reflexivity]]).
Qed.

 
Lemma tbl37_rangeU : forall sel, 0 <= sel < 21 ->
  0 <= nthN (Z.to_N sel) GzCfgArmsS.GZ_BUFFER_SIZES 0 <= 2^31
  /\ (nthN (Z.to_N sel) GzCfgArmsS.GZ_BUFFER_SIZES 0 <> 2^31 -> nthN (Z.to_N sel) GzCfgArmsS.GZ_BUFFER_SIZES 0 <= 65536)
  /\ bv_unsigned (sx32 (Z_to_bv 64 (nthN (Z.to_N sel) GzCfgArmsS.GZ_BUFFER_SIZES 0))) mod 2^32
     = nthN (Z.to_N sel) GzCfgArmsS.GZ_BUFFER_SIZES 0.
Proof.
  intros sel R.
  assert (FB : forallb (fun s => (0 <=? s) && (s <=? 2^31) && ((s =? 2^31) || (s <=? 65536))
                                 && (bv_unsigned (sx32 (Z_to_bv 64 s)) mod 2^32 =? s)) GzCfgArmsS.GZ_BUFFER_SIZES = true)
    by (vm_compute; reflexivity).
  assert (L : length GzCfgArmsS.GZ_BUFFER_SIZES = 21%nat) by reflexivity.
  assert (IN : In (nthN (Z.to_N sel) GzCfgArmsS.GZ_BUFFER_SIZES 0) GzCfgArmsS.GZ_BUFFER_SIZES)
    by (rewrite nthN_nth; apply nth_In; rewrite L; lia).
  pose proof (proj1 (forallb_forall _ _) FB _ IN) as H. cbv beta in H.
  set (s := nthN (Z.to_N sel) GzCfgArmsS.GZ_BUFFER_SIZES 0) in *. clearbody s.
  apply andb_true_iff in H as [H H4]. apply andb_true_iff in H as [H H3]. apply andb_true_iff in H as [H1 H2].
  apply Z.leb_le in H1. apply Z.leb_le in H2. apply Z.eqb_eq in H4. apply orb_true_iff in H3.
  split; [lia|]. split; [| exact H4].
  intros NE. destruct H3 as [H3|H3]; [apply Z.eqb_eq in H3; contradiction | apply Z.leb_le in H3; exact H3].
Qed.



Lemma GZ_HINV_WANT_instU : GzBufferLawsS.GZ_HINV_WANT_lawS GzRepsC.gz_rhinvC GzRepsC.gz_whinvC.
Proof.
  intros m m' L p g v Hs Hv _. unfold GzRepsC.gz_rhinvC, GzRepsC.gz_whinvC. split.
  - intros H. first [ exact (GzBufferLawsS.gz_rhinv_set_want g v H Hv)
                    | (destruct H as [H HW]; split;
                       [exact (GzBufferLawsS.gz_rhinv_set_want g v H Hv) | first [exact HW | (destruct g; exact HW)]]) ].
  - unfold GzCallP.gz_whinv. intros [Hw _]. split.
    + exact (GzBufferLawsS.gz_wokw_set_want g v Hw Hs Hv).
    + intros Hne. exfalso. apply Hne. destruct g. cbn in *. exact Hs.
Qed.

 
Definition chb_m (d : DS) : Z := if d_fe d <=? d_pc d then 0 else znth (d_prog d) (d_pc d).
Definition chd_m (d : DS) : DS := if d_fe d <=? d_pc d then d else sd_pc d (d_pc d + 1).

Lemma sd_pc_same : forall (d : DS), sd_pc d (d_pc d) = d.
Proof. intros d. destruct d. reflexivity. Qed.
Lemma vm_rel_sd_pc : forall hp PAY CFG (d : DS) c x, vm_rel hp PAY CFG d c -> vm_rel hp PAY CFG (sd_pc d x) (set_pc c x).
Proof. intros hp PAY CFG d c x R. destruct d. unfold vm_rel in *. cbn in *. tauto. Qed.
Lemma vm_wf_sd_pc : forall (d : DS) x, vm_wf d -> d_op_off d <= x <= d_fe d -> vm_wf (sd_pc d x).
Proof. intros d x W R. destruct d. destruct W. constructor; cbn in *; try assumption; lia. Qed.

Lemma chb_m_range : forall d, vm_wf d -> 0 <= chb_m d < 256.
Proof.
  intros d WF. pose proof (vw_prog _ WF) as WP. unfold chb_m. destruct (d_fe d <=? d_pc d); [lia|].
  unfold znth. destruct (Z.ltb_spec (d_pc d) 0); [lia|].
  destruct (nth_error (d_prog d) (Z.to_nat (d_pc d))) eqn:EN.
  - rewrite (nth_error_nth _ _ _ EN). exact (proj1 (Forall_forall _ _) WP _ (nth_error_In _ _ EN)).
  - rewrite nth_overflow by (apply nth_error_None; exact EN). lia.
Qed.

Lemma u8_val_model : forall (d : DS) c, mv_pc c = d_pc d -> mv_frame_end c = d_fe d ->
  Forall (fun b => 0 <= b < 256) (d_prog d) -> 0 <= d_pc d -> u8_val c (to_bytes (d_prog d)) = chb_m d.
Proof.
  intros d c E1 E2 FB PC. unfold u8_val, chb_m. rewrite E1, E2.
  destruct (Z.ltb_spec (d_pc d) (d_fe d)); destruct (Z.leb_spec (d_fe d) (d_pc d)); try lia; try reflexivity.
  apply PA_fr_lib.zbyte_at_to_bytes; assumption.
Qed.

Lemma vm_rel_chd : forall hp PAY CFG (d : DS) c, vm_rel hp PAY CFG d c -> vm_rel hp PAY CFG (chd_m d) (set_pc c (u8_pc c)).
Proof.
  intros hp PAY CFG d c R. pose proof R as (E1 & E2 & E3 & E4 & E5 & _). unfold chd_m, u8_pc. rewrite E3, E5.
  destruct (Z.leb_spec (d_fe d) (d_pc d)); destruct (Z.ltb_spec (d_pc d) (d_fe d)); try lia.
  - pose proof (vm_rel_sd_pc hp PAY CFG d c (d_pc d) R) as R'. rewrite sd_pc_same in R'. exact R'.
  - apply vm_rel_sd_pc. exact R.
Qed.

Lemma vm_wf_chd : forall (d : DS), vm_wf d -> vm_wf (chd_m d).
Proof.
  intros d WF. pose proof (vw_cur _ WF) as CUR. unfold chd_m. destruct (Z.leb_spec (d_fe d) (d_pc d)); [exact WF|].
  apply vm_wf_sd_pc; [exact WF| lia].
Qed.

Lemma chd_fields : forall (d : DS), d_arena (chd_m d) = d_arena d /\ d_h (chd_m d) = d_h d /\ d_t (chd_m d) = d_t d
  /\ d_blocks (chd_m d) = d_blocks d /\ d_prog (chd_m d) = d_prog d /\ d_cfg (chd_m d) = d_cfg d
  /\ d_sched32 (chd_m d) = d_sched32 d /\ d_alloc_n (chd_m d) = d_alloc_n d /\ d_steps (chd_m d) = d_steps d
  /\ d_out_bytes (chd_m d) = d_out_bytes d /\ d_fe (chd_m d) = d_fe d /\ d_op_off (chd_m d) = d_op_off d.
Proof. intros d. unfold chd_m. destruct (d_fe d <=? d_pc d); [repeat split| destruct d; repeat split]. Qed.

Lemma chd_pc : forall (d : DS), d_pc d <= d_fe d -> d_pc d <= d_pc (chd_m d) <= d_fe d.
Proof. intros d H. unfold chd_m. destruct (Z.leb_spec (d_fe d) (d_pc d)); [lia| destruct d; cbn in *; lia]. Qed.

Lemma mf_sd_pc : forall (d : DS) x, d_pc d <= x <= d_fe d -> mf 0 d (sd_pc d x).
Proof. intros d x R. destruct d; constructor; cbn in *; try reflexivity; try lia; try (exists []; reflexivity). Qed.

Lemma signed_lit : forall z, -2^63 <= z < 2^63 -> bv_signed (Z_to_bv 64 z) = z.
Proof.
  intros z R. rewrite Z_to_bv_signed. apply bv_swrap_small.
  assert (H : bv_half_modulus 64 = 2^63) by (vm_compute; reflexivity). rewrite H. lia.
Qed.

 
Lemma locals_C4 : forall segs (m : word -> option byte) A (bs : list byte), rw_cells segs m A [CB 248 bs] ->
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

Lemma locals_merge : forall segs (m : word -> option byte) A x y w, length x = 128%nat -> length y = 116%nat ->
  rw_cells segs m A [CB 128 x; C4 w; CB 116 y] -> rw_cells segs m A [CB 248 (x ++ le4 w ++ y)].
Proof.
  intros segs m A x y w Lx Ly [[Wf Hb] Hw]. split; [split|].
  - cbn [cells_wf cell_wf]. split; [rewrite !length_app, Mem.length_le4, Lx, Ly; reflexivity| exact I].
  - cbn [cells_bytes cbytes] in Hb |- *. rewrite !app_nil_r in *. exact Hb.
  - cbn [cells_size csize] in Hw |- *. exact Hw.
Qed.

 
Lemma gzrep_gzerror_cells : forall segs gz_defrep gz_infrep (m : word -> option byte) L p g,
  GzStateP.gzrep segs gz_defrep gz_infrep m L p g -> 0 < p ->
  exists msg, GzqLeaf.gzerror_cells segs m p (GzStateS.gz_mode g) (GzStateS.gz_err g) msg.
Proof.
  intros segs gz_defrep gz_infrep m L p g HR P0.
  pose proof (GzqRepCellsP.gzrep_bounds segs gz_defrep gz_infrep m L p g HR) as (B0 & B1 & Hr).
  destruct HR as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                  Hs & Hc & L1 & L2 & L3 & L4 & _).
  unfold GzStateS.gz_ranges in Hr. exists (bv_unsigned (Z_to_bv 64 ma)).
  unfold GzqLeaf.gzerror_cells.
  split; [exact P0|]. split; [exact B1|]. split; [tauto|]. split; [tauto|].
  split; [pose proof (bv_unsigned_in_range 64 (Z_to_bv 64 ma)) as R; unfold bv_modulus in R; exact R|].
  split; [pose proof (GzqRepCellsP.rw_cells_slice segs m p _ 4 1 Hc) as X; cbn in X; exact X|].
  split; [pose proof (GzqRepCellsP.rw_cells_slice segs m p _ 23 1 Hc) as X; cbn in X; exact X|].
  pose proof (GzqRepCellsP.rw_cells_slice segs m p _ 25 1 Hc) as X; cbn in X. rewrite Z_to_bv_bv_unsigned. exact X.
Qed.

Lemma choice_val : forall b (n : N), 0 <= b -> Z.of_N (Z.to_N b mod n) = b mod Z.of_N n.
Proof. intros b n H. rewrite N2Z.inj_mod, Z2N.id by lia. reflexivity. Qed.

Lemma chd_sd : forall (d : DS), exists x, chd_m d = sd_pc d x.
Proof.
  intros d. unfold chd_m. destruct (d_fe d <=? d_pc d); [exists (d_pc d); symmetry; apply sd_pc_same| eexists; reflexivity].
Qed.

Lemma cells_size_map_C8L : forall (l : list word), Z.of_nat (cells_size (map C8 l)) = 8 * Z.of_nat (length l).
Proof.
  induction l as [|x l IH]; [reflexivity|]. cbn [map cells_size length]. rewrite Nat2Z.inj_add, IH. cbn [csize]. lia.
Qed.

 
Lemma mbind_ret_inv38 : forall {A B} (m : Prog.M A) (f : A -> Prog.M B) b,
  Prog.mbind m f = Prog.MRet b -> exists a, m = Prog.MRet a /\ f a = Prog.MRet b.
Proof.
  intros A B m f b H. destruct m as [a| bs k| c| k]; cbn in H;
    [exists a; split; [reflexivity| exact H]| discriminate H| discriminate H| discriminate H].
Qed.

Lemma gzsp_rc_cases : forall {G} hk gzerr strerr g lv st (s s' : G) r g',
  GzSetparamsM.gzsetparams_m hk gzerr strerr g lv st s = Prog.MRet ((r, g'), s') ->
  r = Z_OK \/ r = Z_STREAM_ERROR \/ r = GzStateS.gz_err g'.
Proof.
  intros G hk gzerr strerr g lv st s s' r g' H. unfold GzSetparamsM.gzsetparams_m in H.
  match type of H with context [if ?c then _ else _] => destruct c end.
  { cbv [ZIface.sret] in H. injection H as E1 E2 E3. subst. right; left; reflexivity. }
  cbv [ZIface.sbind] in H. apply mbind_ret_inv38 in H as ([g1 s1] & _ & H). cbn [fst snd] in H.
  match type of H with context [if ?c then _ else _] => destruct c end.
  { cbv [ZIface.sret] in H. injection H as E1 E2 E3. subst. left; reflexivity. }
  apply mbind_ret_inv38 in H as ([[r1 g2] s2] & _ & H). cbn [fst snd] in H.
  destruct (r1 =? -1).
  { cbv [ZIface.sret] in H. injection H as E1 E2 E3. subst. right; right; reflexivity. }
  apply mbind_ret_inv38 in H as ([[r2 g3] s3] & _ & H). cbn [fst snd] in H.
  destruct (r2 =? -1); cbv [ZIface.sret] in H; injection H as E1 E2 E3; subst; [right; right; reflexivity| left; reflexivity].
Qed.



Lemma In_set_nth38 : forall {A : Type} (l : list A) n v x, In x (set_nth n l v) -> x = v \/ In x l.
Proof.
  intros A l. induction l as [|a l IH]; intros [|n] v x H; cbn in H |- *; try tauto.
  - destruct H as [<-|H]; [left; reflexivity | right; right; exact H].
  - destruct H as [<-|H]; [right; left; reflexivity|].
    destruct (IH n v x H) as [E|E]; [left; exact E | right; right; exact E].
Qed.

Lemma ztinv_refileU : forall (d d' : DS) i e' s er, ZtInvU.ztinv d ->
  d_t d' = DslZlibS.zt_set_errno (DslZlibS.zt_set_sys (d_t d) s) er -> d_h d' = set_nthN i (d_h d) e' ->
  (forall z ds, h_p e' <> Some (ZO_def z ds)) -> (forall z st, h_p e' <> Some (ZO_inf z st)) ->
  (forall g0, h_p e' = Some (ZO_gz g0) -> (GzStateS.gz_mode g0 = GzStateS.GZ_READ /\ h_n e' = DslZlibS.GZ_R)
                                          \/ (GzStateS.gz_mode g0 = GzStateS.GZ_WRITE /\ h_n e' = DslZlibS.GZ_W)) ->
  GzRdErrno.erange er ->
  ZtInvU.ztinv d'.
Proof.
  intros d d' i e' s er ZI ET EH ND NI NG ER.
  first [ destruct ZI as (Z1 & Z2 & Z3 & Z4 & Z5 & Z6 & Z7 & Z8 & Z9 & Z10 & Z11 & Z12 & Z13) | destruct ZI as (Z1 & Z2 & Z3 & Z4 & Z5 & Z6 & Z7 & Z8 & Z9 & Z10 & Z11 & Z12) ].
  assert (IN : forall e, In e (d_h d') -> e = e' \/ In e (d_h d)).
  { intros e He. rewrite EH, set_nthN_set_nth in He. exact (In_set_nth38 _ _ _ _ He). }
  destruct Z1 as [Z1a Z1b]. destruct Z8 as [Z8a Z8b]. destruct Z10 as [Z10a Z10b].
  unfold ZtInvU.ztinv, ZtInvU.HDR_IDS_FRESH, ZtInvU.IBUF_IDS, ZtInvU.DEF_GZHEAD_NUL, ZtInvU.INF_HEAD_IDS, ZtInvU.IHDR_VIEW,
    ZtInvU.INF_HEAD_FIT, ZtInvU.DEF_GZHEAD_XLEN, ZtInvU.HEAD_ROLES, ZtInvU.INF_CAR, ZtInvU.WIN_BYTES, ZtInvU.DEF_HDRP,
    ZtInvU.GZ_SLOT_MODE, ZtInvU.def_hdr_ok in *.
  rewrite ET. set (t0 := d_t d) in *. clearbody t0. destruct t0. cbn [DslZlibS.zt_set_errno DslZlibS.zt_set_sys] in *.
  repeat match goal with |- _ /\ _ => split end.
  all: first [ assumption
             | (intros e g0 He Hp; destruct (IN e He) as [->|He']; [exact (NG g0 Hp) | exact (Z12 e g0 He' Hp)])
             | intros e z x He Hp; destruct (IN e He) as [->|He'];
               [ exfalso; first [exact (ND z x Hp) | exact (NI z x Hp)]
               | first [ exact (Z3 e z x He' Hp) | exact (Z4 e z x He' Hp) | exact (Z6 e z x He' Hp)
                       | exact (Z7 e z x He' Hp) | exact (Z8a e z x He' Hp) | exact (Z8b e z x He' Hp)
                       | exact (Z9 e z x He' Hp) | exact (Z11 e z x He' Hp) ] ]
             | (intros e z x He Hp Hn; destruct (IN e He) as [->|He'];
                [ exfalso; first [exact (ND z x Hp) | exact (NI z x Hp)]
                | first [ exact (Z6 e z x He' Hp Hn) | exact (Z7 e z x He' Hp Hn) ] ])
             | (hnf; rewrite ET; cbn; unfold GzRdErrno.erange in ER; first [exact ER | lia])
             | (match goal with |- ?G => idtac "ZTINV_LEFT" G end; fail 1) ].
Qed.

Lemma mf_chd : forall (d : DS), d_pc d <= d_fe d -> mf 0 d (chd_m d).
Proof.
  intros d H. unfold chd_m. destruct (Z.leb_spec (d_fe d) (d_pc d)); [apply mf_refl; lia| apply mf_sd_pc; lia].
Qed.



Lemma zlift_exit_fields38 : forall (d d' : DS), GzArmCallSU.zlift_exitU d d' ->
  d_h d' = d_h d /\ d_arena d' = d_arena d /\ d_steps d' = d_steps d
  /\ d_t d' = DslZlibS.zt_set_errno (DslZlibS.zt_set_sys (d_t d) (DslZlibS.zt_sys (d_t d'))) (DslZlibS.zt_errno (d_t d')).
Proof.
  intros d d' H. unfold GzArmCallSU.zlift_exitU in H.
  split; [rewrite H; reflexivity|]. split; [rewrite H; reflexivity|]. split; [rewrite H; reflexivity|].
  rewrite H at 1. reflexivity.
Qed.

 
Lemma hs_rel_set_nth38 : forall (hp : option DslZlibS.zobj -> Z -> Prop) (hs : list (handle DslZlibS.zobj)) cs i e' e0,
  hs_rel hp hs cs -> (forall c, h_rel hp (nth i hs e0) c -> h_rel hp e' c) -> hs_rel hp (set_nth i hs e') cs.
Proof.
  intros hp hs. induction hs as [|e hs IH]; intros [|c cs] [|i] e' e0 R K; cbn in R |- *; try tauto.
  - destruct R as [R1 R2]. split; [apply K; exact R1 | exact R2].
  - destruct R as [R1 R2]. split; [exact R1 | exact (IH cs i e' e0 R2 K)].
Qed.

Lemma vm_wf_sd_h38 : forall (d : DS) hs, vm_wf d -> length hs = 16%nat ->
  Forall (fun e => 0 <= h_kind e <= 64 /\ 0 <= h_n e < 2^64) hs -> vm_wf (sd_h d hs).
Proof. intros d hs W L F. destruct d. destruct W. constructor; cbn in *; assumption. Qed.

Lemma vm_rel_sd_h38 : forall hp PAY CFG (d : DS) hs c,
  vm_rel hp PAY CFG d c -> hs_rel hp hs (mv_h c) -> vm_rel hp PAY CFG (sd_h d hs) c.
Proof. intros hp PAY CFG d hs c R H. destruct d. unfold vm_rel in *. cbn in *. tauto. Qed.

Lemma set_nth_length38 : forall {A : Type} (l : list A) i v, length (set_nth i l v) = length l.
Proof. intros A l. induction l as [|a l IH]; intros [|i] v; cbn; try reflexivity. rewrite IH. reflexivity. Qed.

Lemma cells_size_C4_38 : forall w, Z.of_nat (cells_size [C4 w]) = 4.
Proof. intros w. reflexivity. Qed.

Section SU37.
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
  Hypothesis LR_HP_SOME : LR_HP_SOME_lawSU hp.
  Hypothesis LR_REFILE_GZ : LR_REFILE_GZ_lawSU GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC GzRepsC.gz_whinvC librep.
  Hypothesis LR_ZTINV : LR_ZTINV_lawSU librep.
  Hypothesis LR_BLKS : LR_BLKS_lawSU librep.
  Hypothesis Z37S : zstepS 37%N = GzCfgArmsS.op_gz_buffer ps_so set_so_ps.
  Hypothesis BK37S : BudLift.bud_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 37%N.
  Hypothesis BKK37S : BlkLift.blk_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 37%N.
  Hypothesis HGET0 : hget0_siteSU.hget0_siteSU_stmt.
  Hypothesis NOTE : note_siteGSU.note_siteGSU_stmt.
   

  Lemma presSU_monoG : forall F (W W' : Z -> Prop) (m m' : mem), presSU F W m m' -> (forall a, W a -> W' a) -> presSU F W' m m'.
  Proof using.
    intros F W W' m m' P H a Ha HC. apply P; [exact Ha|].
    unfold pclientSU in *. destruct HC as [[H1 H2]|HC]; [left; split; [exact H1| intros X; apply H2, H, X]| right; exact HC].
  Qed.

   
  Lemma presSU_V_of_munch : forall F st L (Wl : list (Z * Z)) (m m' : mem),
    RHEAP st (ac_lb F ++ L) m -> ATOP <= ac_sp F - SU_DS_FRAME ->
    munch Wl m m' -> wmono psegsUS m m' -> Forall (fun iv : Z * Z => forall a, fst iv <= a < snd iv -> winVSU F a) Wl ->
    presSU F (winVSU F) m m'.
  Proof using.
    intros F st L Wl m m' HP SPA MU WM FW a Ha HC. pose proof ATOP_lo as AL. split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia.
    assert (OUT : forall x, ~ winVSU F x -> outside Wl x).
    { intros x Hx. clear MU. induction Wl as [|[l h] W IH]; cbn; [exact I|]. inversion FW as [|iv W' F1 F2]; subst. cbn in F1.
      split; [| apply IH; exact F2]. intros R. apply Hx. apply F1. exact R. }
    apply OUT. unfold pclientSU, winVSU, PRELRO_LO, GLOBALS_TOP, SU_V_OFF, SU_DS_FRAME in *.
    destruct HC as [[H1 H2]|[HC|[HC NU]]]; [exact H2| |].
    - destruct HC as (b & Hb & Hr). pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb))) as (_ & _ & _ & R4 & _). lia.
    - lia.
  Qed.

  

  Lemma presSU_of_munchG : forall F (Wp : Z -> Prop) (Wl : list (Z * Z)) (m m' : mem),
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

  

  Lemma choice_stepSU : forall (n : N) {B : Type} (k : N -> MD PState bptr DslZlibS.zt DslZlibS.zobj B)
      (F : actxSU) (d : DS) st (m : mem) c (Q : B * DS -> PState -> machine_state -> Prop) (sp : Z)
      (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (FR : bvmap 5 word) (fc : bv 32),
    suactx_ok F -> MemInvSUc librep hp F d st m c ->
    (forall (m' : mem) (y11 y12 y13 : word),
       MemInvSUc librep hp F (chd_m d) st m' (set_pc c (u8_pc c)) ->
       munch [(ac_sp F + SU_V_OFF + 16, ac_sp F + SU_V_OFF + 24)] m m' -> wmono psegsUS m m' ->
       presSU F (winVSU F) m m' -> 0 <= chb_m d < 256 -> mf 0 d (chd_m d) ->
       implM psegsUS (k (if (n =? 0)%N then 0%N else (Z.to_N (chb_m d) mod n)%N) (chd_m d)) st Q
         (MS (mkR x1 (wz sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (chb_m d)) y11 y12 y13 x14 x15 x16 x17
                  x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (ret_pc x1) fc None m' (seg_rom psegsUS))) ->
    implM psegsUS (bindD (dsl_choice n) k d) st Q
      (MS (mkR x1 (wz sp) x3 x4 x5 x6 x7 x8 x9 (wz (ac_sp F + SU_V_OFF)) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz U_DSL_U8) fc None m (seg_rom psegsUS)).
  Proof using LR_FRAME LR_VM.
    intros n B k F d st m c Q sp x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
           x28 x29 x30 x31 FR fc AOK MC K.
    pose proof MC as (LA & LBL & V & REL & WF & CH & SCR & HP & CB & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR
                      & SYS & SB & MEMI & ST & AUX & G23).
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & _).
    pose proof (vw_prog _ WF) as WP. pose proof (vw_cur _ WF) as CUR.
    pose proof (chb_m_range d WF) as B0R.
    match goal with |- implM _ _ _ _ ?ms0 => set (MS0 := ms0) end.
    eapply implMD_bind with (Q1 := fun r s' ms' => r = ((if (n =? 0)%N then 0%N else (Z.to_N (chb_m d) mod n)%N), chd_m d)
                                                  /\ s' = st /\ ms' = MS0).
    { unfold dsl_choice.
      eapply implMD_bind with (Q1 := fun r s' ms' => r = (chb_m d, chd_m d) /\ s' = st /\ ms' = MS0).
      - unfold dsl_u8. apply implMD_pure. apply evt_done. split; [| split; reflexivity].
        unfold chb_m, chd_m. destruct (d_fe d <=? d_pc d); reflexivity.
      - intros a d' s' ms' (EA & -> & ->). injection EA as -> ->.
        apply implMD_ret. apply evt_done. split; [reflexivity| split; reflexivity]. }
    intros a d' s' ms' (EA & -> & ->). injection EA as -> ->.
    destruct (u8_pre_ofA_r2_proof.u8_pre_ofA_r2_proof hp F d st m c LA LBL AOK V REL WF CH HP IB1 IB2 IB3)
      as (WFC & UPRE & PAY0 & PAYT).
    apply PA_fr_lib.implM_prefix'. unfold MS0, wz, U_DSL_U8.
    eapply evt_mono.
    { apply (dsl_u8_spec (ac_sp F + SU_V_OFF) c (to_bytes (d_prog d)) m FR fc x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9
               x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31);
        [exact V| (unfold u8ro; rewrite E1; exact PAY)| exact MEMI| exact UPRE]. }
    intros ms' (y11 & y12 & y13 & m' & -> & MU & WM & MI' & V' & U8R).
    rewrite (u8_val_model d c E3 E5 WP ltac:(lia)).
    pose proof (chd_fields d) as (FA & FH & FT & FB & FP & FC & FS & FN & FST & FO & FFE & FOO).
    assert (WBW : PA_fr_lib.wbelow [(ac_sp F + SU_V_OFF + 16, ac_sp F + SU_V_OFF + 24)] (ac_lo F) (ac_sp F + SU_V_OFF + 648)).
    { unfold PA_fr_lib.wbelow. repeat constructor; cbn; unfold ARM_STACK_SU, SU_DS_FRAME, SU_V_OFF in *; lia. }
    apply K.
    - eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d (chd_m d) st m m' _ c (set_pc c (u8_pc c)));
        first [ exact AOK| exact MC| exact MU| exact WM| exact WBW| exact MI'| exact V'
              | (apply vm_rel_chd; exact REL) | (apply vm_wf_chd; exact WF)
              | reflexivity | assumption | lia | idtac ].
      eapply (stk_transport_disjoint psegsUS); [exact ST| exact MU| exact WM|].
      eapply (PA_fr_lib.wbelow_disjoint _ (ac_sp F + SU_V_OFF + 16) (ac_sp F + SU_V_OFF + 24));
        [unfold PA_fr_lib.wbelow; repeat constructor; cbn; lia| unfold SU_V_OFF; lia].
    - exact MU.
    - exact WM.
    - eapply presSU_V_of_munch; [exact HP| unfold ARM_STACK_SU, SU_DS_FRAME in *; lia| exact MU| exact WM|].
      apply Forall_cons; [| apply Forall_nil]. cbn. intros q Hq. unfold winVSU, SU_V_OFF in *. lia.
    - exact B0R.
    - apply mf_chd. lia.
  Qed.

  Theorem su37_core : arm_stmtSUx zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 37%N.
  Proof using HGET0 LR_BLKS LR_FRAME LR_HP_NZ LR_HP_SOME LR_KINDS LR_REFILE_GZ LR_VM LR_ZTINV NOTE Z37S.
    unfold arm_stmtSUx.
    intros F d st ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
           AOK [c MC] DI ROOM NB0 LSV SV LOC -> -> FRM FSZ GR XK.
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC).
     
    cbn [dtD_step zlib_targetSP zlib_targetS zlib_targetS_e]. unfold z_stepS.
    change ((37 =? 27)%N) with false. change ((28 <=? 37)%N) with true. cbv iota.
    apply PA_fr_lib.implMD_pure_bind. cbn [fst snd].
    first [ rewrite (proj2 (Z.ltb_ge _ _) (proj1 (FSZ ltac:(lia))))
          | rewrite (proj2 (Z.ltb_ge _ _) (FSZ ltac:(lia))) ].
    rewrite Z37S. unfold GzCfgArmsS.op_gz_buffer.
    rewrite S37_ENTRY_arm.
     
    apply PA_fr_lib.implM_prefix'. apply ss37_s0. apply evt_done.
    eapply implMD_bind.
    { unfold wz.
      eapply (HGET0 GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC GzRepsC.gz_whinvC librep hp LR_FRAME LR_VM
                LR_KINDS LR_HP_NZ F d st m c K_GZ (ac_sp F - SU_DS_FRAME));
        first [ exact AOK | exact MC | (cbn; tauto) | (unfold ARM_STACK_SU, SU_DS_FRAME in *; lia)
              | (match goal with |- ?G => idtac "SU37_HG_LEFT" G end; fail 1) ]. }
    cbv beta. intros w d2 st2 ms2 PO2.
    destruct PO2 as (y1 & y11 & y12 & y13 & y14 & y15 & m2 & -> & -> & ED & MC2 & A0R & FOUND & MU2 & WM2 & PR2).
    cbn [snd] in ED, MC2. cbn [fst] in A0R, FOUND. subst d2. cbn [fst snd].
    set (pv := match w with Some (slot, _) => nthN slot (pws c) 0 | None => 0 end) in *.
    set (d2 := sd_pc d (if d_pc d <? d_fe d then d_pc d + 1 else d_pc d)) in *.
    set (c2 := set_pc c (if d_pc d <? d_fe d then d_pc d + 1 else d_pc d)) in *.
    assert (MF2 : mf 0 d d2).
    { apply mf_sd_pc. pose proof MC as (LA0 & LBL0 & _ & _ & WF0 & _). pose proof (vw_cur _ WF0).
      destruct (Z.ltb_spec (d_pc d) (d_fe d)); lia. }
    rewrite (ret_pc_even S37_RET_HGET) by (unfold S37_RET_HGET; cbn; lia).
     
    apply PA_fr_lib.implM_prefix'. apply ss37_s1. apply evt_done.
    eapply (choice_stepSU 21%N _ F d2 st m2 c2 _ (ac_sp F - SU_DS_FRAME)); [exact AOK| exact MC2|].
    intros m3 z11 z12 z13 MC3 MU3 WM3 PR3 B1R MF3. cbv beta.
    rewrite (ret_pc_even S37_RET_U8) by (unfold S37_RET_U8; cbn; lia).
    set (c3 := set_pc c2 (u8_pc c2)) in *.
    set (d3 := chd_m d2) in *.
     
    assert (SV3 : rw_cells psegsUS m3 (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) (map C8 sv)).
    { pose proof (cells_size_map_C8L sv) as CS. rewrite LSV in CS.
      eapply (rw_cells_transport psegsUS); [| exact MU3| exact WM3| rewrite CS; cbn [disjoint_from]; unfold SU_V_OFF, SU_DS_FRAME, SU_DS_SAVES_OFF; lia].
      eapply (rw_cells_transport psegsUS); [exact SV| exact MU2| exact WM2| rewrite CS; cbn [disjoint_from]; unfold SU_V_OFF, SU_DS_FRAME, SU_DS_SAVES_OFF; lia]. }
    assert (LOC3 : rw_cells psegsUS m3 (ac_sp F - SU_DS_FRAME) [CB 248 loc]).
    { eapply (rw_cells_transport psegsUS); [| exact MU3| exact WM3| cbn [cells_size csize disjoint_from]; unfold SU_V_OFF, SU_DS_FRAME; lia].
      eapply (rw_cells_transport psegsUS); [exact LOC| exact MU2| exact WM2| cbn [cells_size csize disjoint_from]; unfold SU_V_OFF, SU_DS_FRAME; lia]. }
    assert (PRA3 : presSU F (winArmSU F) m m3).
    { eapply PA_fr_lib.presSU_trans; [eapply presSU_monoG; [exact PR2| intros q X; left; exact X]|].
      eapply presSU_monoG; [exact PR3| intros q X; left; exact X]. }
    assert (MFA : arm_frame d d3).
    { assert (M3 : mf (0 + 0) d d3) by (apply (mf_trans 0 0 d d2 d3); [exact MF2| exact MF3| lia| lia]).
      apply (mf_arm_frame (0 + 0) d d3 M3). unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia. }
     
    apply PA_fr_lib.implM_prefix'. unfold wz in *.
    eapply (ss37_s2 _ (ac_sp F - SU_DS_FRAME) pv (chb_m d2)); [exact A0R| exact B1R| |].
    -  
      intros PZ. apply evt_done.
      destruct w as [[slot e]|].
      + exfalso. destruct FOUND as (_ & _ & _ & _ & _ & P0). unfold pv in PZ. lia.
      + cbv iota. apply implMD_ret. apply evt_done.
        unfold arm_postSU.
        do 31 eexists. split; [reflexivity|].
        split; [exact FRM|]. split; [unfold DSL_SKIP; lia|].
        split; [exists c3; exact MC3|].
        split; [exact SV3|]. split; [exact LOC3|]. split; [exact PRA3| exact MFA].
    -  
      intros PNZ q10 q11 q12.
      destruct w as [[slot e]|]; [| exfalso; apply PNZ; reflexivity].
      assert (PVE : pv = nthN slot (pws c) 0) by reflexivity.
      destruct FOUND as (SL & EE & HK & HPN & HPA & P0). rewrite <- PVE in HPA, P0.
      apply evt_done.
       
      destruct (chd_sd d2) as [x3 E3].
      assert (DF : d_h d3 = d_h d /\ d_t d3 = d_t d /\ d_blocks d3 = d_blocks d /\ d_arena d3 = d_arena d
                   /\ d_alloc_n d3 = d_alloc_n d /\ d_steps d3 = d_steps d /\ d_live d3 = d_live d
                   /\ d_out_bytes d3 = d_out_bytes d /\ d_sched32 d3 = d_sched32 d /\ d_cfg d3 = d_cfg d
                   /\ d_prog d3 = d_prog d).
      { unfold d3. rewrite E3. unfold d2. destruct d; cbn; repeat split. }
      destruct DF as (DH3 & DT3 & DB3 & DA3 & DN3 & DS3 & DL3 & DO3 & DSC3 & DC3 & DP3).
      destruct (proj1 (MemInvSUc_NL librep hp F d3 st m3 c3) MC3) as (LA3 & LBL3 & MNL3 & LR3).
      pose proof MNL3 as (V3 & REL3 & WF3 & CH3 & SCR3 & HP3 & BRK3 & AEF3 & SO3 & PAY3 & CFG3 & B13 & B23 & B33 & ERR3
                          & SOP3 & PRE3 & SYS3 & SB3 & MEMI3 & ST3 & AUX3 & GZB3).
      lazymatch type of GZB3 with _ /\ _ => destruct GZB3 as [GZB3 ASTRm] | _ => idtac end.
      destruct (LR_KINDS m3 d3 (pws c3) LA3 LBL3 LR3) as (KE & KG & _).
      assert (EIN : In e (d_h d3)).
      { rewrite DH3, EE. rewrite nthN_nth. apply nth_In. pose proof (vw_h_len _ WF3) as HL. rewrite DH3 in HL. lia. }
      pose proof (KE e EIN) as (_ & _ & _ & _ & _ & _ & KGZ & _).
      destruct (proj1 KGZ HK) as (g & HPG).
      assert (HPG3 : h_p (nthN slot (d_h d3) h_empty) = Some (ZO_gz g)) by (rewrite DH3, <- EE; exact HPG).
      pose proof (KG slot g SL HPG3) as HINV.
      change (pws c3) with (pws c) in HINV. rewrite <- PVE in HINV.
      destruct HINV as (GRP & GRD & GWR).
      pose proof (HStoreKitSU.gzrep_cells37U GzRepsC.gz_defrepC GzRepsC.gz_infrepC m3 _ pv g GRP)
        as (CM & CS & CW & CE & (ma & CMSG) & BIS & PP0 & P248 & GRG & GMODE).
      pose proof GRG as (_ & _ & RMODE & _ & RSIZE & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RERR & _ & _).
      destruct BIS as (k0 & Hk0 & HA0 & Hn0).
      assert (K0L : In k0 LBL3) by exact (LibBlkMap.bmap_In _ _ _ _ Hk0).
      assert (K0F : In k0 (ac_lb F ++ LA3 ++ LBL3)) by (apply in_or_app; right; apply in_or_app; right; exact K0L).
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 K0F) as (KR1 & KR2 & KR3 & KR4 & KR5).
      assert (PTR : 0 < pv /\ pv mod 8 = 0).
      { split; [lia|]. rewrite <- HA0. Z.div_mod_to_equations. lia. }
      pose proof ATOP_lo as AL.
      assert (PVA : pv + 248 <= ATOP) by lia.
      assert (SPA : ATOP <= ac_sp F - SU_DS_FRAME) by (unfold ARM_STACK_SU, SU_DS_FRAME in *; lia).
       
      cbv iota. rewrite HPG. cbv iota.
      change ((21 =? 0)%N) with false. cbv iota.
      set (sel := chb_m d2 mod 21) in *.
      assert (SELR : 0 <= sel < 21) by (apply Z.mod_pos_bound; lia).
      assert (ESEL : (Z.to_N (chb_m d2) mod 21)%N = Z.to_N sel).
      { unfold sel. rewrite Z2N.inj_mod by lia. reflexivity. }
      rewrite ESEL.
      apply PA_fr_lib.implM_prefix'.
       
      eapply (ss37_ld _ (ac_sp F - SU_DS_FRAME) pv sel (nthN (Z.to_N sel) GzCfgArmsS.GZ_BUFFER_SIZES 0) m3);
        [exact SELR | exact MEMI3 | exact (tbl37_cellU m3 sel MEMI3 SELR) |].
      pose proof (tbl37_rangeU sel SELR) as (SZR & SZW & SZX).
      set (sz := nthN (Z.to_N sel) GzCfgArmsS.GZ_BUFFER_SIZES 0) in *.
       
      match goal with |- evt _ ?Q (MS (mkR ?y1 ?y2 ?y3 ?y4 ?y5 ?y6 ?y7 ?y8 ?y9 _ _ _ _ _ ?y15 ?y16 ?y17 ?y18 ?y19 ?y20
                                         ?y21 ?y22 ?y23 ?y24 ?y25 ?y26 ?y27 ?y28 ?y29 ?y30 ?y31) ?FR0 _ ?fc0 None _ _) =>
        enough (GEN : forall (m4 : mem) (rv : Z) (g' : GzStateS.gzst) (u11 u12 u13 u14 : word),
                  (rv, g') = GzBufferS.gzbuffer_m g sz -> rv = 0 \/ rv = -1 ->
                  munch [(pv + 44, pv + 48)] m3 m4 -> wmono psegsUS m3 m4 -> mem_inv psegsUS m4 ->
                  GzStateP.gz_handle_inv psegsUS GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC GzRepsC.gz_whinvC m4
                    (LibBlkMap.bmap (d_blocks d3) LBL3) pv g' ->
                  evt psegsUS Q (MS (mkR y1 y2 y3 y4 y5 y6 y7 y8 y9 (Z_to_bv 64 rv) u11 u12 u13 u14 y15 y16 y17 y18 y19
                                         y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
                                    FR0 (ret_pc y1) fc0 None m4 (seg_rom psegsUS)))
      end.
      {  
        eapply (BufferUbsan.lower _ pv (GzStateS.gz_mode g) (GzStateS.gz_size g) sz m3).
        - exact MEMI3.
        - lia.
        - right. unfold GzBufferStmtP.gzbuffer_cells. split; [lia|]. split; [lia|]. split; [exact RMODE|].
          split; [exact RSIZE|]. split; [exact CM|]. split; [exact CS|]. exists (Z_to_bv 64 (GzStateS.gz_want g)). exact CW.
        - right. exact PTR.
        -  
          intros u11 u12 u13 u14 HST.
          apply (GEN m3 (GzBufferStmtP.gzbuffer_ret pv (GzStateS.gz_mode g) (GzStateS.gz_size g) sz) g u11 u12 u13 u14).
          + unfold GzBufferS.gzbuffer_m, GzBufferStmtP.gzbuffer_stores, GzBufferStmtP.gzbuffer_ret in *. cbv zeta.
            rewrite (proj2 (Z.eqb_neq pv 0)) in * by lia. rewrite HST. reflexivity.
          + unfold GzBufferStmtP.gzbuffer_ret, GzBufferS.gzbuffer_rc.
            repeat match goal with |- context [if ?c then _ else _] => destruct c end;
              first [left; reflexivity | right; reflexivity].
          + apply munch_refl.
          + apply wmono_refl.
          + exact MEMI3.
          + exact (conj GRP (conj GRD GWR)).
        -  
          intros m4 u11 u12 u13 u14 HST CW4 MU4 WM4 MI4.
          assert (RC0 : GzBufferS.gzbuffer_rc (GzStateS.gz_mode g) (GzStateS.gz_size g) sz = 0).
          { unfold GzBufferStmtP.gzbuffer_stores, GzBufferStmtP.gzbuffer_ret in HST.
            rewrite (proj2 (Z.eqb_neq pv 0)) in HST by lia. apply Z.eqb_eq. exact HST. }
          assert (SZ0 : GzStateS.gz_size g = 0 /\ sz < 2^31).
          { revert RC0. unfold GzBufferS.gzbuffer_rc.
            destruct (negb ((GzStateS.gz_mode g =? GzStateS.GZ_WRITE) || (GzStateS.gz_mode g =? GzStateS.GZ_READ))); [discriminate|].
            destruct (Z.leb_spec (2^31) sz); [discriminate|].
            destruct (Z.eqb_spec (GzStateS.gz_size g) 0); cbn [negb]; [intros _; split; assumption | discriminate]. }
          destruct SZ0 as [SZ0 SZL].
          assert (WANTR : 8 <= GzBufferS.gzbuffer_want sz <= 65536).
          { assert (sz <= 65536) by (apply SZW; clear - SZL; lia). unfold GzBufferS.gzbuffer_want.
            destruct (Z.ltb_spec 8 sz); lia. }
          assert (PW : forall x : word, ~ (pv + 44 <= bv_unsigned x < pv + 48) -> m4 x = m3 x).
          { intros x Hx. apply MU4. split; [exact Hx | exact I]. }
          apply (GEN m4 0 (GzStateS.gz_set_want (GzBufferS.gzbuffer_want sz) g) u11 u12 u13 u14).
          + unfold GzBufferS.gzbuffer_m. cbv zeta. rewrite RC0. reflexivity.
          + left; reflexivity.
          + exact MU4.
          + exact WM4.
          + exact MI4.
          + split; [| split].
            * apply (HStoreKitSU.gzrep_set_want_munch37U GzRepsC.gz_defrepC GzRepsC.gz_infrepC m3 m4 _ pv g _
                       GzReadFrameHU.gz_defrepC_heap_frame GzReadFrameHU.gz_infrepC_heap_frame GRP);
                [unfold GzStateS.gz_u32; lia | | exact MU4 | exact WM4 | exact CW4].
              intros b k Hb Hk. pose proof (LibBlkMap.bmap_In _ _ _ _ Hk) as KL.
              pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3
                            ltac:(apply in_or_app; right; apply in_or_app; right; exact KL)) as (R1 & _ & R3 & R4 & _).
              clear - R1 R3 R4 AL. pose proof ATOP_hi. lia.
            * intros MR. exact (proj1 (GZ_HINV_WANT_instU m3 m4 _ pv g _ SZ0 WANTR PW) (GRD MR)).
            * intros MW. destruct (GWR MW) as [HV WH].
              split; [exact HV | exact (proj2 (GZ_HINV_WANT_instU m3 m4 _ pv g _ SZ0 WANTR PW) WH)]. }
       
      intros m4 rv g' u11 u12 u13 u14 EG RV MU4 WM4 MI4 GHI4.
      assert (GF : GzStateS.gz_mode g' = GzStateS.gz_mode g /\ GzStateS.gz_err g' = GzStateS.gz_err g
                   /\ GzStateS.gz_blks g' = GzStateS.gz_blks g /\ GzStateS.gz_skip g' = GzStateS.gz_skip g
                   /\ GzStateS.gz_pos g' = GzStateS.gz_pos g /\ GzStateS.gz_have g' = GzStateS.gz_have g).
      { unfold GzBufferS.gzbuffer_m in EG. cbv zeta in EG. injection EG as _ Eg. rewrite Eg.
        destruct (GzBufferS.gzbuffer_rc (GzStateS.gz_mode g) (GzStateS.gz_size g) sz =? 0); repeat split; reflexivity. }
      destruct GF as (GM & GE & GB & GSK & GPO & GHV).
      rewrite <- EG. cbv iota.
      rewrite (ret_pc_even S37_RET_GZB) by (unfold S37_RET_GZB; cbn; lia).
       
      assert (LOC4 : rw_cells psegsUS m4 (ac_sp F - SU_DS_FRAME) [CB 248 loc]).
      { eapply (rw_cells_transport psegsUS); [exact LOC3 | exact MU4 | exact WM4 |].
        cbn [disjoint_from cells_size csize]. clear - PVA SPA. lia. }
      destruct (locals_C4 psegsUS m4 _ loc LOC4) as (lx & ly & lw & Llx & Lly & SPL4).
      assert (CW4 : rw_cells psegsUS m4 (ac_sp F - SU_DS_FRAME + 128) [C4 lw]).
      { pose proof (GzqRepCellsP.rw_cells_slice psegsUS m4 _ _ 1 1 SPL4) as X. cbn in X. exact X. }
       
      eapply (ss37_s3 _ (ac_sp F - SU_DS_FRAME) sel _ _ lw _ m4); [exact SELR | exact MI4 | exact CW4 |].
      intros m5 CW5 MU5 WM5 MI5.
      pose proof GHI4 as (GZR4 & _ & _).
      destruct (gzrep_gzerror_cells psegsUS _ _ m4 _ pv g' GZR4 ltac:(lia)) as (msg & GEC4).
      assert (MODE4 : GzqLeaf.gz_mode_ok (GzStateS.gz_mode g') = true).
      { rewrite GM. unfold GzqLeaf.gz_mode_ok. destruct GMODE as [-> | ->]; [reflexivity| apply orb_true_r]. }
      assert (PHI : pv + 248 <= ac_sp F - SU_DS_FRAME + 128) by (clear - PVA SPA; lia).
      assert (GEC5 : GzqLeaf.gzerror_cells psegsUS m5 pv (GzStateS.gz_mode g') (GzStateS.gz_err g') msg).
      { destruct GEC4 as (G1 & G2 & G3 & G4 & G5 & C1 & C2 & C3).
        split; [exact G1|]. split; [exact G2|]. split; [exact G3|]. split; [exact G4|]. split; [exact G5|].
        split; [eapply (rw_cells_transport psegsUS); [exact C1| exact MU5| exact WM5| cbn [disjoint_from cells_size csize]; lia]|].
        split; [eapply (rw_cells_transport psegsUS); [exact C2| exact MU5| exact WM5| cbn [disjoint_from cells_size csize]; lia]|].
        eapply (rw_cells_transport psegsUS); [exact C3| exact MU5| exact WM5| cbn [disjoint_from cells_size csize]; lia]. }
      eapply (InspectUbsan.error _ pv (ac_sp F - SU_DS_FRAME + 128) (GzStateS.gz_mode g') (GzStateS.gz_err g') msg
                m5 _ _).
      { exact MI5. }
      { right. split; [exact GEC5| unfold GzHandleSU.gz_ptrU; exact PTR]. }
      { right. pose proof (@ATOP_range rc) as AR. unfold ATOP_MIN, ATOP_MAX in AR.
        split; [clear - SPA AL AR; unfold SU_DS_FRAME in *; lia|].
        split; [clear - ATR AB47; unfold SU_DS_FRAME, SU_TR_FRAME in *; lia|].
        split; [clear - A16; unfold SU_DS_FRAME; Z.div_mod_to_equations; lia|].
        split; [exists (Z_to_bv 64 0); exact CW5| right; clear - PHI; lia]. }
      { intros e11 e12 e13 NS. exfalso. unfold GzqLeaf.gzerror_stores in NS. rewrite MODE4 in NS.
        rewrite (proj2 (Z.eqb_neq pv 0)) in NS by lia.
        rewrite (proj2 (Z.eqb_neq (ac_sp F - SU_DS_FRAME + 128) 0)) in NS
          by (clear - SPA AL; pose proof (@ATOP_range rc) as AR; unfold ATOP_MIN, ATOP_MAX in AR; lia).
        cbn in NS. discriminate NS. }
      intros m6 e11 e12 e13 STO CE6 MU6 WM6 MI6.
      rewrite (ret_pc_even S37_RET_GZERR) by (unfold S37_RET_GZERR; cbn; lia).
      pose proof GEC5 as (_ & _ & _ & ER5 & _). unfold GzStateS.gz_s32 in ER5.
       
      eapply (ss37_s4 _ (ac_sp F - SU_DS_FRAME) (GzStateS.gz_err g')); [exact ER5| exact MI6| exact CE6|].
      apply evt_done.
       
      apply PA_fr_lib.implMD_modify_bind. cbv beta.
      set (d6 := sd_h d3 (set_nthN slot (d_h d3) {| h_kind := K_GZ; h_p := Some (ZO_gz g'); h_n := h_n e |})) in *.
       
      assert (E3x : nth (N.to_nat slot) (d_h d3) h_empty = e).
      { rewrite DH3, <- nthN_nth. symmetry. exact EE. }
      assert (HS6 : hs_rel hp (set_nthN slot (d_h d3) {| h_kind := K_GZ; h_p := Some (ZO_gz g'); h_n := h_n e |})
                      (mv_h c3)).
      { assert (HS3 : hs_rel hp (d_h d3) (mv_h c3)) by (clear - REL3; unfold vm_rel in REL3; tauto).
        rewrite set_nthN_set_nth. apply (hs_rel_set_nth38 hp _ _ _ _ h_empty HS3).
        rewrite E3x. intros [[k p] n] (Hk & Hp & Hr & Hn). unfold h_rel. cbn [h_kind h_p h_n].
        rewrite HPG in Hp. pose proof (LR_HP_NZ _ _ Hp) as PNZ7.
        split; [rewrite Hk; exact HK|]. split; [apply LR_HP_SOME; clear - PNZ7 Hr; lia|]. split; [exact Hr | exact Hn]. }
      assert (WF6 : vm_wf d6).
      { apply vm_wf_sd_h38; [exact WF3 | rewrite set_nthN_set_nth, set_nth_length38; exact (vw_h_len _ WF3) |].
        pose proof (vw_h _ WF3) as FH3. rewrite set_nthN_set_nth. apply Forall_forall. intros x Hx.
        destruct (In_set_nth38 _ _ _ _ Hx) as [->|Hx'].
        - pose proof (proj1 (Forall_forall _ _) FH3 e EIN) as (K1 & N1). cbn [h_kind h_n]. rewrite <- HK.
          split; [exact K1 | exact N1].
        - exact (proj1 (Forall_forall _ _) FH3 x Hx'). }
      assert (REL6 : vm_rel hp (ac_pay F) (ac_cfg F) d6 c3) by (apply vm_rel_sd_h38; [exact REL3 | exact HS6]).
      assert (GZB6 : forall i g0, (i < 16)%N ->
                       h_p (nthN i (set_nthN slot (d_h d3) {| h_kind := K_GZ; h_p := Some (ZO_gz g'); h_n := h_n e |})
                              h_empty) = Some (ZO_gz g0) ->
                       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.gz_runU (d_steps d3) g0).
      { intros i g0 Hi Hg. rewrite nthN_nth, set_nthN_set_nth in Hg.
        destruct (N.eq_dec i slot) as [->|NEi].
        - rewrite nth_set_nth_same in Hg by (rewrite (vw_h_len _ WF3); clear - SL; lia).
          cbn in Hg. injection Hg as <-.
          pose proof (GZB3 slot g SL HPG3) as GR3.
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.gz_runU,
            OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.gz_lowU,
            OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.gz_sum in *.
          rewrite GSK, GPO, GHV. exact GR3.
        - rewrite nth_set_nth_other in Hg by (clear - NEi; lia).
          rewrite <- nthN_nth in Hg. exact (GZB3 i g0 Hi Hg). }
       
      assert (FW4 : Forall (fun iv : Z * Z => exists k, In k LBL3 /\ blk_addr k <= fst iv /\ snd iv <= blk_addr k + blk_size k)
                      [(pv + 44, pv + 48)]).
      { apply Forall_cons; [| apply Forall_nil]. exists k0. split; [exact K0L|]. cbn. clear - HA0 Hn0; lia. }
      pose proof (HStoreKitSU.minvnl_hstore37U hp F d3 _ st m3 m4 c3 LA3 LBL3 _ _ AOK MNL3 MU4 WM4 MI4 FW4 REL6 WF6 GZB6)
        as NL4.
       
      pose proof (LR_BLKS m3 _ (pws c3) LA3 LBL3 LR3) as (PB3 & LBR3).
      assert (ND3 : List.NoDup (map fst (d_blocks d3))) by (rewrite DB3; exact (proj2 (di_ids _ DI))).
      assert (NB3 : List.NoDup (map blk_id LBL3)).
      { pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP3) as ND. rewrite !map_app in ND.
        exact (HStoreKitSU.nodup_app_r37U _ _ (HStoreKitSU.nodup_app_r37U _ _ ND)). }
      assert (KAP : forall b kk k', In b (GzStateS.gz_blks g) -> LibBlkMap.bmap (d_blocks d3) LBL3 b = Some kk ->
                      In k' (LibBlkMap.lrems (GzStateS.gz_blks g) (d_blocks d3) LBL3) -> blk_id k' <> blk_id kk)
        by (intros b kk k' Hb Hkk Hk'; exact (HStoreKitSU.lrems_apart37U _ _ _ b kk k' LBR3 ND3 NB3 Hb Hkk Hk')).
      assert (DISJ : forall k1 k2, In k1 (ac_lb F ++ LA3 ++ LBL3) -> In k2 (ac_lb F ++ LA3 ++ LBL3) ->
                       blk_id k1 <> blk_id k2 ->
                       blk_addr k1 + blk_size k1 <= blk_addr k2 \/ blk_addr k2 + blk_size k2 <= blk_addr k1)
        by (intros k1 k2 H1 H2 NE; exact (RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ k1 k2 HP3 H1 H2 NE)).
      assert (INF : forall k, In k LBL3 -> In k (ac_lb F ++ LA3 ++ LBL3))
        by (intros k Hk; apply in_or_app; right; apply in_or_app; right; exact Hk).
      assert (KRG : forall k, In k (ac_lb F ++ LA3 ++ LBL3) -> 0 < blk_addr k /\ 0 <= blk_size k
                      /\ blk_addr k + blk_size k <= ATOP
                      /\ (blk_addr k + blk_size k <= AddrUS.img_lo \/ AddrUS.img_hi <= blk_addr k)).
      { intros k Hk. pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 Hk) as (R1 & _ & R3 & R4 & R5).
        clear - R1 R3 R4 R5. lia. }
      assert (ARNE : forall b' kk, In b' (lib_arena LA3) -> In kk LBL3 -> blk_id b' <> blk_id kk).
      { intros b' kk Hb' Hkk. apply PA_fr_lib.In_lib_arena in Hb'.
        pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP3) as ND. rewrite app_assoc in ND.
        exact (HStoreKitSU.nodup_map_app37U blk_id _ _ b' kk ND ltac:(apply in_or_app; right; exact Hb') Hkk). }
      assert (ARF : forall b', In b' (lib_arena LA3) -> In b' (ac_lb F ++ LA3 ++ LBL3)).
      { intros b' Hb'. apply PA_fr_lib.In_lib_arena in Hb'. apply in_or_app; right; apply in_or_app; left; exact Hb'. }
      assert (SELF : In (GzStateS.gz_self g) (GzStateS.gz_blks g))
        by (change (GzStateS.gz_blks g) with (GzStateS.gz_self g :: GzStateP.gz_owned g); left; reflexivity).
      assert (DH6 : d_h d6 = set_nthN slot (d_h d3)
                      {| h_kind := K_GZ; h_p := Some (ZO_gz g'); h_n := h_n (nthN slot (d_h d3) h_empty) |}).
      { change (d_h d6) with (set_nthN slot (d_h d3) {| h_kind := K_GZ; h_p := Some (ZO_gz g'); h_n := h_n e |}).
        rewrite DH3, <- EE. reflexivity. }
      pose proof ATOP_hi as AH.
      assert (LR6 : librep m4 d6 (pws c3) LA3 LBL3).
      { refine (LR_REFILE_GZ m3 m4 d3 d6 (pws c3) LA3 LBL3 LBL3 slot g g'
                  (DslZlibS.zt_sys (d_t d3)) (DslZlibS.zt_errno (d_t d3)) [] [] []
                  LR3 SL HPG3 DH6 _ eq_refl (incl_nil_l _) eq_refl eq_refl I ND3 ND3 _ _ GHI4 _ _).
        - change (d_t d6) with (d_t d3). rewrite HStoreKitSU.zt_eta37U. reflexivity.
        -  
          change (d_blocks d6) with (d_blocks d3). rewrite DH6.
          pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.slots_blks_set_nthN (d_h d3) slot
                        {| h_kind := K_GZ; h_p := Some (ZO_gz g'); h_n := h_n (nthN slot (d_h d3) h_empty) |}
                        ltac:(rewrite (vw_h_len _ WF3); clear - SL; lia)) as P3.
          rewrite HPG3 in P3. cbn [h_p OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.obj_blks] in P3.
          rewrite GB in P3.
          apply Permutation_app_inv_r in P3. eapply Permutation_trans; [exact PB3 | apply Permutation_sym; exact P3].
        - eapply HStoreKitSU.ztinv_refile37U; [exact (LR_ZTINV _ _ _ _ _ LR3) | reflexivity | exact DH6
                                             | intros z ds H; discriminate H | intros z st0 H; discriminate H |].
          intros g0 Hp. cbn in Hp. injection Hp as <-. cbn [h_n].
          pose proof (LR_ZTINV _ _ _ _ _ LR3) as ZTI3.
          first [ destruct ZTI3 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ZSM & _)
                | destruct ZTI3 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ZSM) ].
          rewrite DH3, <- EE.
          destruct (ZSM e g EIN HPG) as [[M N]|[M N]]; [left | right]; (split; [rewrite GM; exact M | exact N]).
        - 

          intros a Ha.
          assert (AR0 : 0 <= a < 2^64 /\ ~ (pv <= a < pv + 248)).
          { destruct Ha as [(k' & Hk' & Hr)|[(b' & Hb' & Hr)|Hs]].
            - pose proof (HStoreKitSU.lrems_incl37U _ _ _ _ Hk') as Hk'L.
              pose proof (KAP (GzStateS.gz_self g) k0 k' SELF Hk0 Hk') as NE. pose proof (KRG k' (INF k' Hk'L)) as R'.
              destruct (DISJ k' k0 (INF k' Hk'L) K0F NE) as [D|D]; clear - R' Hr D HA0 Hn0 AH; lia.
            - pose proof (ARNE b' k0 Hb' K0L) as NE. pose proof (KRG b' (ARF b' Hb')) as R'.
              destruct (DISJ b' k0 (ARF b' Hb') K0F NE) as [D|D]; clear - R' Hr D HA0 Hn0 AH; lia.
            - pose proof (KRG k0 K0F) as R0. unfold PDSL_STATICS in Hs. clear - R0 Hs HA0 Hn0 AH; lia. }
          apply MU4. rewrite wa_unsigned by (clear - AR0; lia). split; [clear - AR0; lia | exact I].
        -  
          intros a Ha.
          change (LibBlkMap.bmap (d_blocks d6) LBL3) with (LibBlkMap.bmap (d_blocks d3) LBL3) in Ha.
          change (nthN slot (pws c3) 0) with pv in Ha.
          assert (GBK : exists b kk, In b (GzStateS.gz_blks g) /\ LibBlkMap.bmap (d_blocks d3) LBL3 b = Some kk
                                     /\ blk_addr kk <= a < blk_addr kk + blk_size kk).
          { destruct Ha as [Ha|(b & kk & Hb & _ & Hkk & Hr)].
            - exists (GzStateS.gz_self g), k0. split; [exact SELF|]. split; [exact Hk0 | clear - Ha HA0 Hn0; lia].
            - exists b, kk. split; [rewrite <- GB; exact Hb | split; [exact Hkk | exact Hr]]. }
          destruct GBK as (b & kk & Hb & Hkk & Hr).
          pose proof (LibBlkMap.bmap_In _ _ _ _ Hkk) as KKL. pose proof (KRG kk (INF kk KKL)) as RK.
          split; [| split].
          + intros (k' & Hk' & Hr'). pose proof (HStoreKitSU.lrems_incl37U _ _ _ _ Hk') as Hk'L.
            pose proof (KAP b kk k' Hb Hkk Hk') as NE.
            destruct (DISJ k' kk (INF k' Hk'L) (INF kk KKL) NE) as [D|D]; clear - Hr Hr' D; lia.
          + intros (b' & Hb' & Hr'). pose proof (ARNE b' kk Hb' KKL) as NE.
            destruct (DISJ b' kk (ARF b' Hb') (INF kk KKL) NE) as [D|D]; clear - Hr Hr' D; lia.
          + intros Hs. unfold PDSL_STATICS in Hs. clear - RK Hr Hs; lia. }
      assert (MCI4 : MemInvSUc librep hp F d6 st m4 c3).
      { apply (proj2 (MemInvSUc_NL librep hp F d6 st m4 c3)). exists LA3, LBL3. split; [exact NL4 | exact LR6]. }
       
      replace (ac_sp F - SU_DS_FRAME + 128 + 4) with (ac_sp F - SU_DS_FRAME + 132) in MU6 by (clear; lia).
      assert (MU46 : munch [(ac_sp F - SU_DS_FRAME + 128, ac_sp F - SU_DS_FRAME + 132)] m4 m6)
        by (eapply munch_trans; [exact MU5 | exact MU6]).
      assert (WM46 : wmono psegsUS m4 m6) by (eapply wmono_trans; [exact WM5 | exact WM6]).
      pose proof NL4 as (V4 & _ & _ & _ & _ & HP4 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ST4 & _).
      assert (ST6 : stk psegsUS m6 (ac_lo F) (ac_sp F)).
      { destruct (stk_split psegsUS m4 (ac_lo F) (ac_sp F - SU_DS_FRAME + 128) (ac_sp F) ST4
                    ltac:(clear - ALO ARS; unfold ARM_STACK_SU, SU_DS_FRAME in *; lia)) as [SA7 SB7].
        destruct (stk_split psegsUS m4 (ac_sp F - SU_DS_FRAME + 128) (ac_sp F - SU_DS_FRAME + 132) (ac_sp F) SB7
                    ltac:(clear; unfold SU_DS_FRAME; lia)) as [_ SC7].
        pose proof (stk_of_rw_cells psegsUS m6 _ _ CE6) as SM7. rewrite cells_size_C4_38 in SM7.
        replace (ac_sp F - SU_DS_FRAME + 128 + 4) with (ac_sp F - SU_DS_FRAME + 132) in SM7 by (clear; lia).
        eapply (stk_merge psegsUS m6 (ac_lo F) (ac_sp F - SU_DS_FRAME + 128) (ac_sp F));
          [ eapply (stk_transport_disjoint psegsUS); [exact SA7 | exact MU46 | exact WM46 | cbn [disjoint_from]; clear; lia]
          | eapply (stk_merge psegsUS m6 _ (ac_sp F - SU_DS_FRAME + 132) (ac_sp F));
              [ exact SM7
              | eapply (stk_transport_disjoint psegsUS); [exact SC7 | exact MU46 | exact WM46 | cbn [disjoint_from]; clear; lia]
              | clear; unfold SU_DS_FRAME; lia ]
          | clear - ALO ARS; unfold ARM_STACK_SU, SU_DS_FRAME in *; lia ]. }
      assert (V6 : VAT psegsUS m6 (ac_sp F + SU_V_OFF) c3).
      { unfold VAT in *. eapply (rw_cells_transport psegsUS); [exact V4 | exact MU46 | exact WM46 |].
        rewrite vcells_size. cbn [disjoint_from]. clear; unfold SU_V_OFF, SU_DS_FRAME; lia. }
      assert (MCI6 : MemInvSUc librep hp F d6 st m6 c3).
      { eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d6 d6 st m4 m6
                  [(ac_sp F - SU_DS_FRAME + 128, ac_sp F - SU_DS_FRAME + 132)] c3 c3);
          first [ exact AOK | exact MCI4 | exact MU46 | exact WM46 | exact MI6 | exact ST6 | exact V6 | exact REL6
                | exact WF6 | reflexivity
                | (unfold PA_fr_lib.wbelow; repeat constructor; cbn; clear - ALO ARS;
                   unfold ARM_STACK_SU, SU_DS_FRAME, SU_V_OFF in *; lia)
                | (match goal with |- ?G => idtac "MCI6_LEFT" G end; fail 1) ]. }
       
      assert (LX6 : rw_cells psegsUS m6 (ac_sp F - SU_DS_FRAME) [CB 128 lx]).
      { pose proof (GzqRepCellsP.rw_cells_slice psegsUS m4 _ _ 0 1 SPL4) as X. cbn in X. rewrite ?Z.add_0_r in X.
        eapply (rw_cells_transport psegsUS); [exact X| exact MU46| exact WM46| cbn [cells_size csize disjoint_from]; clear; lia]. }
      assert (LY6 : rw_cells psegsUS m6 (ac_sp F - SU_DS_FRAME + 132) [CB 116 ly]).
      { pose proof (GzqRepCellsP.rw_cells_slice psegsUS m4 _ _ 2 1 SPL4) as X. cbn in X.
        eapply (rw_cells_transport psegsUS); [exact X| exact MU46| exact WM46| cbn [cells_size csize disjoint_from]; clear; lia]. }
      assert (LOC6 : rw_cells psegsUS m6 (ac_sp F - SU_DS_FRAME) [CB 248 (lx ++ le4 (Z_to_bv 64 (GzStateS.gz_err g')) ++ ly)]).
      { apply locals_merge; [exact Llx| exact Lly|].
        apply (proj2 (Startup_kit.rw_cells_app psegsUS m6 _ [CB 128 lx] [C4 (Z_to_bv 64 (GzStateS.gz_err g')); CB 116 ly])).
        split; [exact LX6|].
        apply (proj2 (Startup_kit.rw_cells_app psegsUS m6 _ [C4 (Z_to_bv 64 (GzStateS.gz_err g'))] [CB 116 ly])).
        split.
        - match goal with |- rw_cells _ _ ?A _ => replace A with (ac_sp F - SU_DS_FRAME + 128) by (cbn; clear; lia) end. exact CE6.
        - match goal with |- rw_cells _ _ ?A _ => replace A with (ac_sp F - SU_DS_FRAME + 132) by (cbn; clear; lia) end. exact LY6. }
      assert (SV6 : rw_cells psegsUS m6 (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) (map C8 sv)).
      { pose proof (cells_size_map_C8L sv) as CSV. rewrite LSV in CSV.
        eapply (rw_cells_transport psegsUS); [| exact MU46| exact WM46| rewrite CSV; cbn [disjoint_from]; clear; unfold SU_DS_SAVES_OFF; lia].
        eapply (rw_cells_transport psegsUS); [exact SV3| exact MU4| exact WM4| rewrite CSV; cbn [disjoint_from]; clear - PVA SPA; unfold SU_DS_SAVES_OFF; lia]. }
      assert (FR6 : rw_cells psegsUS m6 (ac_sp F - SU_DS_FRAME)
                      ([CB 248 (lx ++ le4 (Z_to_bv 64 (GzStateS.gz_err g')) ++ ly)] ++ map C8 sv)).
      { apply (proj2 (Startup_kit.rw_cells_app psegsUS m6 _ _ _)). split; [exact LOC6|].
        match goal with |- rw_cells _ _ ?A _ =>
          replace A with (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) by (cbn [cells_size csize]; unfold SU_DS_SAVES_OFF; clear; lia) end.
        exact SV6. }
       
      assert (RCR : -2^31 <= rv < 2^31) by (clear - RV; lia).
      assert (SZU : 0 <= sz < 2^32) by (clear - SZR; lia).
      assert (OB6 : d_out_bytes d6 + 239 < 2^63).
      { change (d_out_bytes d6) with (d_out_bytes d3). rewrite DO3.
        destruct ROOM as (_ & _ & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX in RM3. clear - RM3. lia. }
       
      eapply implMD_bind.
      { eapply (NOTE librep hp LR_FRAME LR_VM towrite_proof_r2_proof.towrite_proof_r2 F (ac_sp F - SU_DS_FRAME) d6 st m6 c3
                  SU_A37_note.ZF_gz_buffer37
                  (SU_A37_note.gb37_line sz rv (GzStateS.gz_err g'))
                  (SU_A37_note.gb37_args sz rv (GzStateS.gz_err g'))
                  S37_FMT [] ([CB 248 (lx ++ le4 (Z_to_bv 64 (GzStateS.gz_err g')) ++ ly)] ++ map C8 sv));
           
          [ exact AOK
          | exact MCI6
          | exact FR6
          | pose proof (cells_size_map_C8L sv) as CSV; rewrite LSV in CSV; cbn [cells_size app csize]; unfold SU_DS_FRAME in *; clear - CSV; lia
          | unfold SU_DS_FRAME; clear - A16; lia
          | clear - ALO ARS; unfold ARM_STACK_SU, SU_DS_FRAME in *; lia
          | clear - ALO ARS; unfold SU_VNOTE_DEPTH, ARM_STACK_SU in *; lia
          | cbn [u64s map app concat]; apply bytes_at_nil; clear - ALO ARS ATR AB47 A16 AL AH SPA;
            unfold SU_DS_FRAME, SU_TR_FRAME, ARM_STACK_SU in *; lia
          | exact SU_A37_note.gb37_fmt_static
          | apply SU_A37_note.gb37_args_static; assumption
          | apply SU_A37_note.gb37_renders_args; assumption
          | apply SU_A37_note.gb37_fp_calls_args
          | apply SU_A37_note.gb37_line_len
          | apply SU_A37_note.gb37_line_bytes
          | unfold zlength; cbn [length Z.of_nat]; unfold SU_V_OFF, SU_DS_FRAME; clear; lia
          | exact OB6
          | exact FRM ]. }
      cbv beta. intros [] d8 st8 ms8 PO8.
      destruct PO8 as (o0 & o1 & o2 & p0 & p1 & p2 & p3 & p4 & p5 & p6 & p7 & o3 & o4 & o5 & o6 & FR8 & fc8 & m8 & -> & FC8 & Ed8
                       & MC8 & FRM8 & PR68 & MU8 & WM8).
      cbn [snd] in Ed8. subst d8. cbn [snd] in MC8.
       
      assert (PC3 : d_pc d3 <= d_fe d3) by (pose proof (vw_cur _ WF3) as CUR3; clear - CUR3; lia).
      assert (MF36 : mf 0 d3 d6).
      { subst d6. constructor; cbn; try reflexivity; try (clear - PC3; lia); try (exists []; reflexivity). }
      assert (PC6 : d_pc d6 <= d_fe d6) by (subst d6; cbn; exact PC3).
      pose proof (SU_A37_note.gb37_line_len sz rv (GzStateS.gz_err g')) as LL1.
      assert (MF68 : mf 1 d6 (PA_model.vnote_d true (SU_A37_note.gb37_line sz rv (GzStateS.gz_err g')) d6))
        by (apply PA_model.vnote_d_mf; [clear - LL1; lia| exact PC6]).
      assert (MF08 : mf (0 + 0 + 0 + 1) d (PA_model.vnote_d true (SU_A37_note.gb37_line sz rv (GzStateS.gz_err g')) d6)).
      { eapply mf_trans; [| exact MF68| lia| lia].
        eapply mf_trans; [| exact MF36| lia| lia].
        eapply mf_trans; [exact MF2| exact MF3| lia| lia]. }
      assert (AF8 : arm_frame d (PA_model.vnote_d true (SU_A37_note.gb37_line sz rv (GzStateS.gz_err g')) d6))
        by (eapply mf_arm_frame; [exact MF08| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
       
      assert (KB : forall b a, In b (ac_lb F) -> blk_addr b <= a < blk_addr b + blk_size b -> a < ac_sp F - SU_DS_FRAME).
      { intros b a Hb Hr. pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3 (in_or_app _ _ _ (or_introl Hb)))
          as (_ & _ & _ & R4 & _). clear - R4 Hr SPA. lia. }
      assert (GT : GLOBALS_TOP <= ac_sp F - SU_DS_FRAME)
        by (clear - SPA AL; pose proof ATOP_lo; unfold GLOBALS_TOP, ARM_STACK_SU, SU_DS_FRAME in *; lia).
      assert (PR34 : presSU F (winArmSU F) m3 m4)
        by exact (HStoreKitSU.presS_heap37U F (winArmSU F) st LA3 LBL3 m3 m4 _ HP3 AOK MU4 WM4 FW4).
      assert (PR45 : presSU F (winArmSU F) m4 m5).
      { eapply presSU_of_munchG; [exact KB| exact GT| exact MU5| exact WM5|].
        apply Forall_cons; [| apply Forall_nil]. cbn [fst snd]. intros q Hq.
        split; [right; unfold winDSU, SU_DS_SAVES_OFF; clear - Hq; lia| clear - Hq; lia]. }
      assert (PR56 : presSU F (winArmSU F) m5 m6).
      { eapply presSU_of_munchG; [exact KB| exact GT| exact MU6| exact WM6|].
        apply Forall_cons; [| apply Forall_nil]. cbn [fst snd]. intros q Hq.
        split; [right; unfold winDSU, SU_DS_SAVES_OFF; clear - Hq; lia| clear - Hq; lia]. }
      assert (PR08 : presSU F (winArmSU F) m m8).
      { eapply PA_fr_lib.presSU_trans; [| eapply presSU_monoG; [exact PR68| intros q X; left; exact X]].
        eapply PA_fr_lib.presSU_trans; [| exact PR56].
        eapply PA_fr_lib.presSU_trans; [| exact PR45].
        eapply PA_fr_lib.presSU_trans; [exact PRA3| exact PR34]. }
       
      pose proof (proj1 (Startup_kit.rw_cells_app psegsUS _ _ [_] _) FRM8) as [LO8 SV8].
      match type of SV8 with rw_cells _ _ ?A _ =>
        replace A with (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) in SV8 by (cbn [cells_size csize]; unfold SU_DS_SAVES_OFF; clear; lia) end.
       
      rewrite (ret_pc_even S37_RET_NOTE) by (unfold S37_RET_NOTE; cbn; lia).
      apply implMD_ret.
      eapply (ss37_s5 _ (ac_sp F - SU_DS_FRAME) rv m8 FR8 fc8); [exact RCR|].
      apply evt_done.
      unfold arm_postSU. cbv beta iota.
      do 31 eexists.
      split; [reflexivity|].
      split; [exact FC8|].
      split; [destruct (rv =? 0); cbv [DSL_OK DSL_LIBERR]; lia|].
      split; [eexists; exact MC8|].
      split; [exact SV8|].
      split; [exact LO8|].
      split; [exact PR08| exact AF8].
  Qed.

  Theorem SU_A37_proof : SU_A37.SU_A37_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof using BK37S BKK37S HGET0 LR_BLKS LR_FRAME LR_HP_NZ LR_HP_SOME LR_KINDS LR_REFILE_GZ LR_VM LR_ZTINV NOTE Z37S.
    unfold SU_A37.SU_A37_stmt. eapply arm_stmtSUxB_of0; [exact su37_core | exact BK37S | exact BKK37S].
  Qed.
End SU37.
