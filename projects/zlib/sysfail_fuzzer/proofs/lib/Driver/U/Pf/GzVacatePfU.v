(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS GzErrorS StrError GzWrite_m GzWriteRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP TrampSysStmt GzCallP GzWriteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS F_memmoveS MemmoveClosedS GzHandleSU GzWriteDSU GzWriteAtSUc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzDpostSeqP ZliftSKitP GzStateRebuildP GzWriteDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require MoveBytesS GzWokC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzPrintf_m.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ZBridge SysStep Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzVacateS ZliftSTailP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import GzVacateSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import GzVacateWalkU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface.
Import ListNotations.
Open Scope Z_scope.
#[local] Ltac zs_wrap e ::= rewrite (unsigned_lit_wrap e).
#[local] Ltac zs_wrap_in e H ::= rewrite (unsigned_lit_wrap e) in H.
#[local] Ltac zs_idioms ::=
  match goal with
  | |- context [Z_to_bv 64 (?e mod 18446744073709551616)%Z] => rewrite (Z_to_bv_mod64 e)
  | |- context [Z_to_bv 64 (?e mod 2^64)%Z] => rewrite (Z_to_bv_mod64 e)
  | |- context [Z.shiftr ((Z.shiftl ?x ?k) mod 2^64) ?k] =>
      rewrite (zb_shl_shr x k) by (first [lia | zrange_nonneg])
  end.
#[local] Ltac zs_idioms_in H ::=
  match type of H with
  | context [Z_to_bv 64 (?e mod 18446744073709551616)%Z] => rewrite (Z_to_bv_mod64 e) in H
  | context [Z_to_bv 64 (?e mod 2^64)%Z] => rewrite (Z_to_bv_mod64 e) in H
  | context [Z.shiftr ((Z.shiftl ?x ?k) mod 2^64) ?k] =>
      rewrite (zb_shl_shr x k) in H by (first [lia | zrange_nonneg])
  end.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).



Local Ltac vac_keep T :=
  lazymatch type of T with
  | Prop =>
      lazymatch T with
      | @eq Z _ _ => idtac | @eq nat _ _ => idtac
      | Z.le _ _ => idtac | Z.lt _ _ => idtac | Z.ge _ _ => idtac | Z.gt _ _ => idtac
      | le _ _ => idtac | lt _ _ => idtac
      | not (@eq Z _ _) => idtac | not (@eq nat _ _) => idtac | not (Z.le _ _) => idtac | not (Z.lt _ _) => idtac
      | not (_ /\ _) => idtac | not (_ \/ _) => idtac | _ /\ _ => idtac
      end
  | _ => idtac
  end.
Local Ltac slia := repeat match goal with H : ?T |- _ => first [vac_keep T; fail 1 | clear H] end; lia.

 
Definition gzc_pre (g : gzst) (pa ma ia oa nx st jk hw ef rs fn : Z) (pad1 pad2 : list byte) : list cell :=
  [c4 (gz_have g); CB 4 pad1; c8 (if gz_next_live g then oa + gz_next g else nx); c8 (gz_pos g);
   c4 (gz_mode g); c4 (gz_fd g); c8 pa; c4 (gz_size g); c4 (gz_want g);
   c8 ia; c8 oa; c4 (gz_direct g);
   c4 (pick (gz_rd g) (gz_junk g) jk); c4 (pick (gz_rd g) (gz_how g) hw); c4 (gz_again g);
   c8 (pick (gz_rd g) (gz_start g) st); c4 (pick (gz_rd g) (gz_eof g) ef); c4 (gz_past g);
   c4 (gz_level g); c4 (gz_strategy g);
   c4 (pick (negb (gz_rd g)) (gz_reset g) rs); c4 (pick (negb (gz_rd g)) (gz_finish g) fn);
   c8 (gz_skip g); c4 (gz_err g); CB 4 pad2; c8 ma].
Definition gzc_post (g : gzst) (oa no ao : Z) (zr1 zr2 : list byte) : list cell :=
  [c4 (gz_avail_in g); CB 12 zr1; c8 (if gz_has_def g then gz_ptr_val oa (gz_next_out g) else no);
   c4 (pick (gz_has_def g) (gz_avail_out g) ao); CB 76 zr2].

Lemma gzc_split : forall g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2,
  gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 =
  gzc_pre g pa ma ia oa nx st jk hw ef rs fn pad1 pad2
  ++ [c8 (if gz_avail_in g =? 0 then ni else gz_ptr_val ia (gz_next_in g))] ++ gzc_post g oa no ao zr1 zr2.
Proof. reflexivity. Qed.

Lemma gzc_pre_size : forall g pa ma ia oa nx st jk hw ef rs fn pad1 pad2,
  cells_size (gzc_pre g pa ma ia oa nx st jk hw ef rs fn pad1 pad2) = 136%nat.
Proof. reflexivity. Qed.

 
Lemma gzc_set136 : forall (m : mem) p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 v,
  gz_avail_in g = 0 ->
  rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  rw_cells psegsUS m (p + 136) [c8 v] ->
  rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st jk hw ef rs fn v no ao pad1 pad2 zr1 zr2).
Proof.
  intros m p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 v A0 Hc Hv.
  rewrite gzc_split in Hc |- *. rewrite A0 in Hc |- *. cbn [Z.eqb] in Hc |- *.
  apply rw_cells_app in Hc as [H1 H2]. apply rw_cells_app in H2 as [_ H3].
  apply rw_cells_app. split; [exact H1|]. apply rw_cells_app. rewrite gzc_pre_size in *.
  split; [exact Hv | exact H3].
Qed.

 
Lemma gzc_get136 : forall (m : mem) p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2,
  rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  rw_cells psegsUS m (p + 136) [c8 (if gz_avail_in g =? 0 then ni else gz_ptr_val ia (gz_next_in g))].
Proof.
  intros m p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 Hc.
  rewrite gzc_split in Hc. apply rw_cells_app in Hc as [_ H2]. apply rw_cells_app in H2 as [H3 _].
  rewrite gzc_pre_size in H3. exact H3.
Qed.

 
Definition vac_tail (pr : Z * gzst * list Z) : Z * gzst :=
  let '(_, g1, _) := pr in
  if gz_avail_in g1 =? 0 then (0, gz_set_next_in (GpBuf 0) g1) else
  let bs := gzv_inb g1 in
  let moved := firstn (Z.to_nat (gz_avail_in g1))
                 (skipn (Z.to_nat (match gz_next_in g1 with GpBuf k => k | GpAt _ => 0 end)) bs) in
  (if gz_size g1 <? gz_avail_in g1 then 1 else 0, gz_set_next_in (GpBuf 0) (gzv_set_inb (moved ++ skipn (length moved) bs) g1)).

 
Lemma vac_wokwc_avail0 : forall g, GzWriteRun.gz_wokwc g -> gz_avail_in g = 0 ->
  GzWriteRun.gz_wokwc (gz_set_next_in (GpBuf 0) g).
Proof.
  intros g [[HM [W1 [W2 [W3 [W4 [W5 [W6 [W7 [S0 S1]]]]]]]]] WX] A1. split; [| exact WX].
  refine (conj HM (conj W1 (conj W2 (conj W3 (conj W4 (conj W5 (conj W6 (conj W7 (conj S0 _))))))))).
  intros Hs. destruct (S1 Hs) as (E1 & E2 & E3 & E4 & E5).
  split; [exact E1 |]. split; [exact E2 |].
  split; [right; left; split; [exact A1 | exists 0; split; [reflexivity | cbn; lia]] |].
  split; [exact E4 | exact E5].
Qed.

 
Lemma vac_wokwc_strict : forall g, GzWriteRun.gz_wokwc g ->
  (gz_size g <> 0 ->
     (forall a, gz_next_in g = GpAt a -> a = 0 /\ gz_avail_in g = 0)
     /\ (forall q, gz_next_in g = GpBuf q -> 0 < gz_avail_in g -> q + gz_avail_in g <= gz_size g)) ->
  GzWriteRun.gz_wokw g.
Proof. intros g [C X] HB. exact (conj (GzWokC.gz_wokc_wok g C HB) X). Qed.

 
Lemma vac_forall_firstn : forall {A} (P : A -> Prop) n l, Forall P l -> Forall P (firstn n l).
Proof. intros A P n l H. rewrite <- (firstn_skipn n l) in H. apply Forall_app in H. exact (proj1 H). Qed.
Lemma vac_forall_skipn : forall {A} (P : A -> Prop) n l, Forall P l -> Forall P (skipn n l).
Proof. intros A P n l H. rewrite <- (firstn_skipn n l) in H. apply Forall_app in H. exact (proj2 H). Qed.

Lemma vac_u8arr_rw3 : forall (m : mem) A bs n1 n2 n3 l1 l2 l3,
  u8arr psegsUS m A bs -> bs = l1 ++ l2 ++ l3 -> length l1 = n1 -> length l2 = n2 -> length l3 = n3 ->
  rw_cells psegsUS m A [CB n1 l1; CB n2 l2; CB n3 l3].
Proof.
  intros m A bs n1 n2 n3 l1 l2 l3 [Hb Hw] E <- <- <-. subst bs. split; [split|].
  - cbn [cells_wf cell_wf]. repeat split.
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. exact Hb.
  - cbn [cells_size csize]. rewrite !length_app in Hw.
    replace (length l1 + (length l2 + (length l3 + 0)))%nat with (length l1 + (length l2 + length l3))%nat by lia.
    exact Hw.
Qed.

Lemma vac_rw3_u8arr : forall (m : mem) A n1 n2 n3 l1 l2 l3,
  rw_cells psegsUS m A [CB n1 l1; CB n2 l2; CB n3 l3] -> u8arr psegsUS m A (l1 ++ l2 ++ l3).
Proof.
  intros m A n1 n2 n3 l1 l2 l3 [[Hwf Hb] Hw]. cbn [cells_wf cell_wf] in Hwf. destruct Hwf as (W1 & W2 & W3 & _).
  cbn [cells_bytes cbytes] in Hb. rewrite app_nil_r in Hb. split; [exact Hb|].
  cbn [cells_size csize] in Hw. rewrite !length_app, W1, W2, W3.
  replace (n1 + (n2 + (n3 + 0)))%nat with (n1 + (n2 + n3))%nat in Hw by lia. exact Hw.
Qed.

 
Lemma vac_move_split : forall (j1 X j2 : list byte) q n, length j1 = q -> length X = n ->
  MoveBytesS.move_bytes (j1 ++ X ++ j2) 0 q n = X ++ skipn n (j1 ++ X ++ j2).
Proof.
  intros j1 X j2 q n H1 H2. unfold MoveBytesS.move_bytes, MoveBytesS.mvf.
  assert (E1 : skipn q (j1 ++ X ++ j2) = X ++ j2).
  { rewrite skipn_app. rewrite (skipn_all2 j1) by lia. rewrite H1, Nat.sub_diag. reflexivity. }
  assert (E2 : firstn n (X ++ j2) = X).
  { rewrite firstn_app, H2, Nat.sub_diag. rewrite firstn_all2 by lia. cbn [firstn]. apply app_nil_r. }
  rewrite E1, E2. reflexivity.
Qed.

 
Lemma vac_wokwc_move : forall g b s q (s' : list Z),
  GzWriteRun.gz_wokwc g -> gz_size g <> 0 -> gz_in g = Some (b, s) -> gz_next_in g = GpBuf q -> 0 < gz_avail_in g ->
  0 <= q -> q + gz_avail_in g <= 2 * gz_want g ->
  length s' = length s -> GzWrite_m.byte_list s' ->
  GzWriteRun.gz_wokwc (gz_set_next_in (GpBuf 0) (gz_set_in (Some (b, s')) g)).
Proof.
  intros g b s q s' [[HM [W1 [W2 [W3 [W4 [W5 [W6 [W7 [S0 S1]]]]]]]]] WX] Hs Hin HNX A Q0 QA Ls BL. split; [| exact WX].
  refine (conj HM (conj W1 (conj W2 (conj W3 (conj W4 (conj W5 (conj W6 (conj W7 (conj _ _))))))))).
  - intros E. exfalso. exact (Hs E).
  - intros _. destruct (S1 Hs) as (E1 & (b0 & bs0 & Hin0 & Hl0 & Hb0) & E3 & E4 & E5).
    rewrite Hin in Hin0. injection Hin0 as <- <-.
    split; [exact E1 |].
    split; [exists b, s'; split; [reflexivity | split; [unfold GzWrite_m.zlen in *; rewrite Ls; exact Hl0 | exact BL]] |].
    split; [right; right; exists 0; split; [reflexivity | cbn; lia] |].
    split; [exact E4 | exact E5].
Qed.

 
Lemma vac_ranges_newin : forall g1 b (s' : list Z), gz_ranges g1 -> GzWrite_m.byte_list s' ->
  gz_ranges (gz_set_next_in (GpBuf 0) (gz_set_in (Some (b, s')) g1)).
Proof.
  intros g1 b s' H BL. unfold gz_ranges, gz_bytes_ok in *.
  cbn [gz_set_next_in gz_set_in gz_have gz_pos gz_mode gz_fd gz_size gz_want gz_direct gz_junk gz_how gz_again gz_start
       gz_eof gz_past gz_level gz_strategy gz_reset gz_finish gz_skip gz_err gz_avail_in gz_avail_out gz_path gz_msg gz_in
       gz_out].
  destruct H as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8 & R9 & R10 & R11 & R12 & R13 & R14 & R15 & R16 & R17 & R18 & R19
                 & R20 & R21 & (B1 & B2 & B3 & B4) & PB).
  refine (conj R1 (conj R2 (conj R3 (conj R4 (conj R5 (conj R6 (conj R7 (conj R8 (conj R9 (conj R10 (conj R11 (conj R12
            (conj R13 (conj R14 (conj R15 (conj R16 (conj R17 (conj R18 (conj R19 (conj R20 (conj R21
            (conj (conj B1 (conj B2 (conj BL B4))) _)))))))))))))))))))))).
  exact PB.
Qed.

 
Local Ltac vac_depths_in H :=
  let v := eval vm_compute in GZVACATE_DEPTH_U in change GZVACATE_DEPTH_U with v in H;
  let w := eval vm_compute in GzWriteDSU.GZCOMP_DEPTH_U in change GzWriteDSU.GZCOMP_DEPTH_U with w in H.
Local Ltac vac_depths :=
  let v := eval vm_compute in GZVACATE_DEPTH_U in change GZVACATE_DEPTH_U with v;
  let w := eval vm_compute in GzWriteDSU.GZCOMP_DEPTH_U in change GzWriteDSU.GZCOMP_DEPTH_U with w.

Section VacPf.
  Context {rc : runConstT}.
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.
  Variable sched_rep : mem -> DS -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : mem -> Z -> Prop.
  Variable RATPS : Z.
  Variable prelro0S : mem -> Prop.
  Variable rclientS : list block -> Z -> Z -> Prop.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  #[local] Notation Lof d LBL := (bmapS (DState.d_blocks d) LBL).

  Hypothesis RHF : GZ_RHEAP_FRAME psegsUS RHEAP.
  Hypothesis RHB : GZ_RHEAP_BELOW RHEAP.
  Hypothesis RPS : GZ_RPRES_STK psegsUS rpresS.
  Hypothesis RXF : GZ_RAUXV_FRAME psegsUS rauxv_okS.
  Hypothesis SCF : GZ_SCHED_FRAME psegsUS sched_rep sched_fp.
  Hypothesis SCB : GZ_SCHED_BELOW sched_fp.
  Hypothesis PRF : GZ_PRELRO_FRAME psegsUS prelro0S.
  Hypothesis RHP : GZ_RHEAP_POS RHEAP.
  Hypothesis RHH : GZ_RHEAP_HSTORE psegsUS RHEAP.
  Hypothesis RPX : GZ_RPRES_X psegsUS rpresS.
  Hypothesis RXH : GZ_RAUXV_HSTORE psegsUS RHEAP rauxv_okS.
  Hypothesis APX : GZ_HEAP_APART_XSYS AddrUS.d_fabsent RHEAP sched_fp RATPS.
  Hypothesis RPC : GZ_RPRES_CLIENT psegsUS rpresS rclientS.
  Hypothesis RCA : GZ_RCLIENT_ABOVE rclientS.
  Hypothesis BMI : BMAP_IN bmapS.
  Hypothesis RTR : GzDpostSeqP.GZ_RPRES_TRANS rpresS.
  Hypothesis RWK : GzDpostSeqP.GZ_RPRES_WEAKEN rpresS.
  Hypothesis SHF : GzDpostSeqP.GZ_RPRES_SHIFT rpresS.
  Hypothesis TLB : GzDpostSeqP.GZ_TLS_BELOW RATPS.
  Hypothesis FDH : GZ_DEFREP_HEAP_FRAME psegsUS gz_defrep.
  Hypothesis FIH : GZ_INFREP_HEAP_FRAME psegsUS gz_infrep.
  Hypothesis RHD : GZ_RHEAP_DISJ RHEAP.
  Hypothesis HCOMP : GzWriteAtSUc.zcomp_at5U_c RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS RATPS prelro0S
                       rclientS gz_defrep gz_infrep GzWriteDSU.GZCOMP_DEPTH_U GzWriteDS.GZCOMP_TICKS_D.
   
  #[local] Notation MMV := MemmoveClosedS.memmove_closedS.

  

  Lemma vac_gzrest_newin : forall (m m' : mem) L p g g' pa ma ia oa b s,
    gzrest psegsUS gz_defrep gz_infrep m L p g pa ma ia oa -> NoDup (gz_blks g) -> wmono psegsUS m m' ->
    gz_in g = Some (b, s) ->
    (forall a, gz_zs_kept (p + 136) a -> m' (wa a) = m (wa a)) ->
    (forall b2 k2 a, In b2 (gz_owned g) -> b2 <> b -> L b2 = Some k2 -> blk_addr k2 <= a < blk_addr k2 + blk_size k2 ->
       m' (wa a) = m (wa a)) ->
    gz_path_blk g' = gz_path_blk g -> gz_path g' = gz_path g -> gz_msg g' = gz_msg g -> gz_err g' = gz_err g ->
    gz_out g' = gz_out g -> gz_size g' = gz_size g -> gz_strm g' = gz_strm g -> gz_out_live g' = gz_out_live g ->
    (gz_bufs g' = true -> buf_ok psegsUS m' L (gz_in g') ia (fst (gz_in_live g')) (snd (gz_in_live g'))) ->
    gzrest psegsUS gz_defrep gz_infrep m' L p g' pa ma ia oa.
  Proof using FDH FIH.
    intros m m' L p g g' pa ma ia oa b s (Hpb & Hpc & Hmsg & Hbuf & Hs) ND Hm Hin HZ AW E1 E2 E3 E4 E5 E6 E7 E8 HI.
    unfold gz_blks in ND. rewrite Hin in ND. cbn [app] in ND.
    apply list_relations.list.NoDup_cons_1_2 in ND.
    pose proof ND as NP. apply list_relations.list.NoDup_cons_1_1 in NP.
    apply list_relations.list.NoDup_cons_1_2 in ND. apply list_relations.list.NoDup_cons_1_1 in ND.
    assert (RSTo : forall b0 s0, gz_out g = Some (b0, s0) -> b0 <> b).
    { intros b0 s0 E Eb. subst b0. apply ND. apply list_elem_of_In. apply in_or_app. left. rewrite E. left. reflexivity. }
    assert (RSTm : forall b0 s0, gz_msg g = GzMsg b0 s0 -> b0 <> b).
    { intros b0 s0 E Eb. subst b0. apply ND. apply list_elem_of_In. apply in_or_app. right. apply in_or_app. left.
      rewrite E. left. reflexivity. }
    assert (RSTs : forall b0, In b0 (gz_strm_blks (gz_strm g)) -> b0 <> b).
    { intros b0 H Eb. subst b0. apply ND. apply list_elem_of_In. apply in_or_app. right. apply in_or_app. right. exact H. }
    assert (NPb : gz_path_blk g <> b)
      by (intros E; apply NP; apply list_elem_of_In; left; symmetry; exact E).
    unfold msg_ok in Hmsg. unfold gz_strm_ok in Hs.
    unfold gzrest, msg_ok, gz_bufs, gz_strm_ok. rewrite E1, E2, E3, E4, E5, E6, E7, E8.
    split; [exact Hpb |]. split.
    { destruct Hpb as (k & Hk & HA & Hn). apply (rw_cells_agree psegsUS m m' pa _ Hpc Hm). intros a Hr.
      apply (AW _ k a (in_owned_path g) NPb Hk). cbn [cells_size csize] in Hr. lia. }
    split.
    { destruct (gz_msg g) as [|b0 s0] eqn:Em; [exact Hmsg|].
      destruct Hmsg as (He & (k & Hk & HA & Hn) & Hc). split; [exact He|]. split; [exists k; auto|].
      apply (rw_cells_agree psegsUS m m' ma _ Hc Hm). intros a Hr.
      apply (AW b0 k a (in_owned_msg g b0 s0 Em) (RSTm b0 s0 ltac:(first [exact Em | reflexivity])) Hk).
      cbn [cells_size csize] in Hr. lia. }
    split.
    { intros Hb. split; [apply HI; unfold gz_bufs; rewrite E6; exact Hb |].
      destruct (Hbuf Hb) as [_ Ho].
      apply (buf_ok_agree psegsUS m m' L _ _ _ _ Ho Hm). intros b0 s0 k a E Hk Hr.
      exact (AW b0 k a (in_owned_out g b0 s0 E) (RSTo b0 s0 E) Hk Hr). }
    { destruct (gz_strm g) as [|z ds|z st] eqn:Es; [exact I| |].
      - destruct Hs as [Hd Hk]. split; [|exact Hk].
        apply (FDH m m' L L (p + 136) z ds Hd); [intros; reflexivity| exact Hm|].
        intros a [Hz|(b0 & k & Hb0 & Hk2 & Hr)]; [exact (HZ a Hz) |].
        assert (Ho : In b0 (gz_strm_blks (gz_strm g))) by (rewrite Es; exact Hb0).
        exact (AW b0 k a (in_owned_strm g b0 Ho) (RSTs b0 ltac:(first [exact Ho | exact Hb0])) Hk2 Hr).
      - apply (FIH m m' L L (p + 136) z st Hs); [intros; reflexivity| exact Hm|].
        intros a [Hz|(b0 & k & Hb0 & Hk2 & Hr)]; [exact (HZ a Hz) |].
        assert (Ho : In b0 (gz_strm_blks (gz_strm g))) by (rewrite Es; exact Hb0).
        exact (AW b0 k a (in_owned_strm g b0 Ho) (RSTs b0 ltac:(first [exact Ho | exact Hb0])) Hk2 Hr). }
  Qed.

   
  Lemma vac_gzfp_below : forall st LB LBL (m : mem) L p g a,
    RHEAP st (LB ++ LBL) m -> gz_in_heap L g LBL -> blk_is L (gz_self g) p 248 -> gzfp L p g a -> 0 <= a < ATOP.
  Proof using RHB.
    intros st LB LBL m L p g a HR (ND & HIN & HID) (ks & Hks & HA & HN) [Ha | (b & k & Hb & Hbs & Hk & Ha)].
    - destruct (HIN (gz_self g) ltac:(change (gz_blks g) with (gz_self g :: gz_owned g); left; reflexivity))
        as (k' & Hk' & Hin).
      rewrite Hks in Hk'. injection Hk' as <-.
      destruct (RHB st (LB ++ LBL) m ks HR ltac:(apply in_or_app; right; exact Hin)) as (A0 & A1 & A2). lia.
    - destruct (HIN b Hb) as (k' & Hk' & Hin). rewrite Hk in Hk'. injection Hk' as <-.
      destruct (RHB st (LB ++ LBL) m k HR ltac:(apply in_or_app; right; exact Hin)) as (A0 & A1 & A2). lia.
  Qed.

  Lemma vac_whinv_agree : forall (m m' : mem) L p g,
    gz_whinv psegsUS m L p g -> wmono psegsUS m m' -> (forall a, p <= a < p + 248 -> m' (wa a) = m (wa a)) ->
    gz_whinv psegsUS m' L p g.
  Proof using.
    intros m m' L p g [Hw H136] WM HA. split; [exact Hw|]. intros Hs.
    destruct (H136 Hs) as (b & s & k & Hin & Hk & C). exists b, s, k. split; [exact Hin|]. split; [exact Hk|].
    apply (rw_cells_agree psegsUS m m' _ _ C WM). intros a Ha. apply HA. cbn [cells_size csize c8] in Ha. lia.
  Qed.

  Lemma vac_whandle_agree : forall (m m' : mem) (d : DS) LBL p g,
    gz_whandle psegsUS bmapS gz_defrep gz_infrep m d LBL p g -> wmono psegsUS m m' ->
    (forall a, gzfp (Lof d LBL) p g a -> m' (wa a) = m (wa a)) ->
    gz_whandle psegsUS bmapS gz_defrep gz_infrep m' d LBL p g.
  Proof using FDH FIH.
    intros m m' d LBL p g (Hm & Hr & Hh & Hw & Hi) WM HA.
    split; [exact Hm|].
    split; [exact (gzrep_agree psegsUS gz_defrep gz_infrep m m' _ _ p g FDH FIH Hr WM (fun _ _ => eq_refl) HA)|].
    split; [exact Hh|]. split; [|exact Hi].
    apply (vac_whinv_agree m m' _ p g Hw WM). intros a Ha. apply HA. left. exact Ha.
  Qed.

  Lemma vac_whinv_c_agree : forall (m m' : mem) L p g,
    gz_whinv_c psegsUS m L p g -> wmono psegsUS m m' -> (forall a, p <= a < p + 248 -> m' (wa a) = m (wa a)) ->
    gz_whinv_c psegsUS m' L p g.
  Proof using.
    intros m m' L p g [Hw H136] WM HA. split; [exact Hw|]. intros Hs.
    destruct (H136 Hs) as (b & s & k & Hin & Hk & C). exists b, s, k. split; [exact Hin|]. split; [exact Hk|].
    apply (rw_cells_agree psegsUS m m' _ _ C WM). intros a Ha. apply HA. cbn [cells_size csize c8] in Ha. lia.
  Qed.

  Lemma vac_whandle_c_agree : forall (m m' : mem) (d : DS) LBL p g,
    gz_whandle_c psegsUS bmapS gz_defrep gz_infrep m d LBL p g -> wmono psegsUS m m' ->
    (forall a, gzfp (Lof d LBL) p g a -> m' (wa a) = m (wa a)) ->
    gz_whandle_c psegsUS bmapS gz_defrep gz_infrep m' d LBL p g.
  Proof using FDH FIH.
    intros m m' d LBL p g (Hm & Hr & Hh & Hw & Hi) WM HA.
    split; [exact Hm|].
    split; [exact (gzrep_agree psegsUS gz_defrep gz_infrep m m' _ _ p g FDH FIH Hr WM (fun _ _ => eq_refl) HA)|].
    split; [exact Hh|]. split; [|exact Hi].
    apply (vac_whinv_c_agree m m' _ p g Hw WM). intros a Ha. apply HA. left. exact Ha.
  Qed.

   
  Lemma vac_whandle_c_strict : forall (m : mem) (d : DS) LBL p g,
    gz_whandle_c psegsUS bmapS gz_defrep gz_infrep m d LBL p g ->
    (gz_size g <> 0 ->
       (forall a, gz_next_in g = GpAt a -> a = 0 /\ gz_avail_in g = 0)
       /\ (forall q, gz_next_in g = GpBuf q -> 0 < gz_avail_in g -> q + gz_avail_in g <= gz_size g)) ->
    gz_whandle psegsUS bmapS gz_defrep gz_infrep m d LBL p g.
  Proof using.
    intros m d LBL p g (Hm & Hr & Hh & (W & H136) & Hi) HB.
    exact (conj Hm (conj Hr (conj Hh (conj (conj (vac_wokwc_strict g W HB) H136) Hi)))).
  Qed.

  Theorem gz_vacate_proofU :
    gz_vacate_stmtU RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS RATPS prelro0S
      gz_defrep gz_infrep.
  Proof using RHF RHB RPS RXF SCF SCB PRF RHP RHH RPX RXH APX RPC RCA BMI RTR RWK SHF TLB FDH FIH RHD HCOMP.
    unfold gz_vacate_stmtU, gz_vacate_z.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m st d
      LB LBL p g lo B Ha0 HAL HW HSZ HNULL HPRE.
     
    assert (AL7 : Z.land p 7 = 0)
      by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; change (2 ^ 3) with 8; exact (proj2 HAL)).
    pose proof HW as HW0. pose proof HPRE as HPRE0.
    destruct HW as (HMODE & HREP & HHAVE & HWINV & HHEAP).
    destruct HREP as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                      Hself & Hc & LP1 & LP2 & LZ1 & LZ2 & Hrg & Hrest & Hbf & Hmd & Hap).
    destruct HWINV as (HWOK & H136).
    destruct (H136 HSZ) as (bi & si & ki & Hin & Hki & C136).
    destruct HPRE as ((HR & HLR & HND & HAUX & HSB & (HSC & HSTK & HLOD & HMI & HSYS & HTP4) & HERR & HSCH & HATOP & HBRK)
                      & XPRE).
    destruct XPRE as (HTPR & HSPA & HRA & HFRM & HB47 & HPRL & HLOC & HS32 & HAL0 & HALT & HCFG & HIDS).
    destruct HERR as (_ & HEA & _).
    destruct HWOK as (HWK & HWX).
    destruct HWK as (_ & HW2a & HW2b & _ & _ & _ & _ & _ & _ & HSZ1).
    destruct (HSZ1 HSZ) as (HSW & (bi' & bs & Hin' & Hlen & Hbl) & HNI & _ & _).
    rewrite Hin in Hin'. injection Hin' as <- <-.
     
    destruct Hrest as (Hpb & Hpc & Hmsg & Hbuf & Hstrm).
    assert (HBU : gz_bufs g = true) by (unfold gz_bufs; apply negb_true_iff, Z.eqb_neq; exact HSZ).
    destruct (Hbuf HBU) as [Hbi Hbo].
    pose proof Hbi as Hbi0. unfold buf_ok in Hbi. rewrite Hin in Hbi.
    destruct Hbi as ((ki' & Hki' & HAi & HNi) & Hlh & Hhs & j1 & j2 & Cin).
    rewrite Hki in Hki'. injection Hki' as <-.
    destruct HHEAP as (HNDb & HIN & HID).
    destruct (HIN bi ltac:(change (gz_blks g) with (gz_self g :: gz_owned g); right; exact (in_owned_in g bi si Hin)))
      as (ki2 & Hki2 & HinL).
    rewrite Hki in Hki2. injection Hki2 as <-.
    pose proof (RHB st (LB ++ LBL) m ki HR ltac:(apply in_or_app; right; exact HinL)) as (KA0 & KA1 & KA2).
    pose proof (RHP st (LB ++ LBL) m ki HR ltac:(apply in_or_app; right; exact HinL)) as KPOS.
     
    pose proof Hself as Hself0. destruct Hself as (ks & Hks & HAs & HNs).
    destruct (HIN (gz_self g) ltac:(change (gz_blks g) with (gz_self g :: gz_owned g); left; reflexivity))
      as (ks2 & Hks2 & HsL).
    rewrite Hks in Hks2. injection Hks2 as <-.
    pose proof (RHB st (LB ++ LBL) m ks HR ltac:(apply in_or_app; right; exact HsL)) as (SA0 & SA1 & SA2).
    pose proof (RHP st (LB ++ LBL) m ks HR ltac:(apply in_or_app; right; exact HsL)) as SPOS.
    pose proof (@ATOP_lo rc) as HAT0.
    pose proof (bv_unsigned_in_range 64 sp) as SPR. change (bv_modulus 64) with (2 ^ 64) in SPR.
    vac_depths_in HLOD; vac_depths_in HSYS; vac_depths_in HEA.
    unfold GzWrite_m.zlen in Hlen.
     
    assert (HC' : rw_cells psegsUS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn
                    (if gz_avail_in g =? 0 then gz_ptr_val ia (gz_next_in g) else ni) no ao pad1 pad2 zr1 zr2)).
    { destruct (Z.eqb_spec (gz_avail_in g) 0) as [A0|A0].
      - apply (gzc_set136 m p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 _ A0 Hc).
        rewrite <- HAi. exact C136.
      - exact Hc. }
    clear Hc C136 H136.
     
    assert (AP0 : 0 < p) by slia.
    assert (AP1 : p + 248 <= 2^47) by slia.
    assert (LO0 : 0 <= lo) by slia.
    assert (LO16 : lo + 16 <= bv_unsigned sp) by slia.
    assert (SPH : bv_unsigned sp <= 2^47) by slia.
    assert (PSP : p + 248 <= bv_unsigned sp - 16 \/ bv_unsigned sp <= p) by slia.
    assert (AVB : 0 <= gz_avail_in g < 2^31).
    { destruct HNI as [(a' & E) | [(A0 & _) | (q & _ & Q0 & A1 & A2)]];
        [destruct (HNULL a' E) as (_ & A0); slia | slia | slia]. }
    assert (SZB : 0 <= gz_size g < 2^31) by slia.
     
    assert (EARLY : gz_whandle psegsUS bmapS gz_defrep gz_infrep m d LBL p g ->
                    (let nv := (if gz_avail_in g =? 0 then (if gz_avail_in g =? 0 then gz_ptr_val ia (gz_next_in g) else ni)
                                else gz_ptr_val ia (gz_next_in g)) in
                     nv = 0 \/ (0 < nv /\ nv + gz_avail_in g < 2^47 /\ 0 < ia /\ ia + gz_size g < 2^47
                                /\ nv + gz_avail_in g <= ia + gz_size g)) ->
                    implM psegsUS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun _ => ZIface.sret (0, g)) d) st
                      (gz_vacate_post psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS gz_defrep
                         gz_infrep ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
                      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                          F (Z_to_bv 64 AddrUS.f_gz_vacate) fc None m (seg_rom psegsUS))).
    { intros HWS Hnv.
      apply (proj2 (ZliftSKitP.zliftS_ret raw_malloc raw_free psegsUS _ ZHooksD.G0 (0, g) d st _ _)).
      unfold retD. apply implM_ret.
      eapply (vac_ret0_machine ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                F fc m p g pa ma ia oa nx st0 jk hw ef rs fn _ no ao pad1 pad2 zr1 zr2 lo);
        [exact Ha0 | exact AP0 | exact AL7 | exact AP1 | exact HC' | exact LP1 | exact LP2 | exact LZ1 | exact LZ2 | exact AVB | exact SZB
        | exact HSTK | exact LO0 | exact LO16 | exact SPH | exact HSPA | exact PSP | exact HMI | exact Hnv | ].
      - intros a1' a2' a3' a4' m' MU WM MI' ST'. unfold gz_vacate_post. cbv beta iota. unfold gz_w_post.
        exists t0, t1, t2, a1', a2', a3', a4', a5, a6, a7, t3, t4, t5, t6, F, fc, m', LBL.
        split; [reflexivity|]. split.
        + apply (GzDpostSeqP.gz_call_post_frame psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS
                   prelro0S RHF RHB RPS RXF SCF SCB GZVACATE_DEPTH_U GZVACATE_TICKS_U m st d LB LBL ra sp tp fc lo B
                   (bv_unsigned sp - 16) m' _ HPRE0); [vac_depths; slia | exact MU | exact WM
                   | exact MI' | exact ST'].
        + split; [intros x e He; left; exact He |].
          split; [intros x e k _ _ Hk; exact (BMI _ _ _ _ Hk) |].
          assert (HAG : forall a, gzfp (Lof d LBL) p g a -> m' (wa a) = m (wa a)).
          { intros a Ha.
            pose proof (vac_gzfp_below st LB LBL m (Lof d LBL) p g a HR (conj HNDb (conj HIN HID)) Hself0 Ha) as [Ab0 Ab1].
            apply MU. cbn [outside]. split; [| exact I]. rewrite wa_unsigned by slia. slia. }
          split; [exact (vac_whandle_c_agree m m' d LBL p g HW0 WM HAG) |].
          split; [split; intros b s Hb; exists s; split; [exact Hb | reflexivity | exact Hb | reflexivity] |].
          split; [apply Z.le_refl |].
          split; [intros _; exact (vac_whandle_agree m m' d LBL p g HWS WM HAG) | intros Hz; exfalso; exact (Hz eq_refl)]. }
    unfold vacate_x.
    destruct (gz_next_in g) as [q | a] eqn:HNX.
    - assert (Q0 : 0 <= q /\ q + gz_avail_in g <= 2 * gz_want g).
      { destruct HNI as [(a' & E) | [(A0 & q' & E & Q1) | (q' & E & Q1 & A1 & A2)]].
        - exfalso. congruence.
        - assert (q' = q) by congruence. subst q'. slia.
        - assert (q' = q) by congruence. subst q'. slia. }
      destruct (Z.leb_spec (q + gz_avail_in g) (gz_size g)) as [ROOM | NOROOM].
      +  
        apply EARLY.
        * apply (vac_whandle_c_strict m d LBL p g HW0). intros _. split.
          -- intros a' E. exfalso. congruence.
          -- intros q' E _. assert (q' = q) by congruence. subst q'. exact ROOM.
        * cbv zeta. right. cbn [gz_ptr_val].
          destruct (gz_avail_in g =? 0); slia.
      +  
        clear EARLY.
        cbv iota.
        eapply (ztl_zliftS_sbind_k raw_malloc raw_free psegsUS _ _ ZHooksD.G0
                  (fun hk => GzWrite_m.gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m g [] 0) _ vac_tail).
        { intros [[r g1] e] g0. unfold vac_tail. cbv beta iota zeta. destruct (gz_avail_in g1 =? 0); reflexivity. }
        eapply implM_evt; [| intros ms' H'; exact H'].
        eapply (vac_to_comp_machine ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
                  t5 t6 F fc m p g pa ma ia oa nx st0 jk hw ef rs fn _ no ao pad1 pad2 zr1 zr2 lo);
          [exact Ha0 | exact AP0 | exact AL7 | exact AP1 | exact HC' | exact LP1 | exact LP2 | exact LZ1 | exact LZ2 | exact AVB
          | exact SZB | exact HSTK | exact LO0 | exact LO16 | exact SPH | exact HSPA | exact PSP | exact HMI | | ].
        { cbv zeta. try rewrite HNX. cbn [gz_ptr_val]. destruct (gz_avail_in g =? 0); cbv beta iota; slia. }
        intros a2' a3' a4' m1 MU1 WM1 MI1 ST1 FR1 HC1. cbv beta.
        assert (HW1 : gz_whandle_c psegsUS bmapS gz_defrep gz_infrep m1 d LBL p g).
        { apply (vac_whandle_c_agree m m1 d LBL p g HW0 WM1). intros a Ha.
          pose proof (vac_gzfp_below st LB LBL m (Lof d LBL) p g a HR (conj HNDb (conj HIN HID)) Hself0 Ha) as [Ab0 Ab1].
          apply MU1. cbn [outside]. split; [| exact I]. rewrite wa_unsigned by slia. slia. }
        assert (HPRE1 : gz_call_pre psegsUS AddrUS.d_fabsent RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S GzWriteDSU.GZCOMP_DEPTH_U
                          GzWriteDS.GZCOMP_TICKS_D m1 st d LB LBL (Z_to_bv 64 (AddrUS.f_gz_vacate + 0x60))
                          (Z_to_bv 64 (bv_unsigned sp - 16)) tp fc lo B).
        { pose proof (GzDpostSeqP.gz_call_pre_push (rc:=rc)) as PUSH. unfold GzDpostSeqP.gz_call_pre_push_stmt in PUSH.
          eapply PUSH; clear PUSH.
          all: first [exact RHF | exact RXF | exact SCF | exact SCB | exact PRF | exact TLB | exact HPRE0 | exact MU1
                     | exact WM1 | exact MI1 | exact ST1 | idtac].
          all: try vac_depths.
          all: try unfold GZVACATE_TICKS_U, GzWriteDS.GZCOMP_TICKS_D.
          1: slia. 1: slia. 1: slia. 1: slia. 1: slia. 1: slia. 1: (vm_compute; reflexivity). }
        eapply ztl_implM_post_evt.
        { exact (HCOMP (Z_to_bv 64 (AddrUS.f_gz_vacate + 0x60)) (Z_to_bv 64 (bv_unsigned sp - 16)) gp tp t0 t1 t2 a0 s1 a0
                   (Z_to_bv 64 0) a2' a3' a4' a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m1 st d LB LBL p g 0 []
                   lo B Ha0 ltac:(vm_compute; reflexivity) ltac:(slia) HW1
                   ltac:(intros a' E; rewrite HNX in E; discriminate)
                   ltac:(intros _ a' E; rewrite HNX in E; discriminate) ltac:(intros _; reflexivity) HPRE1). }
        intros [[[r g1] e] d'] st' ms2 HP2.
        unfold gz_c_post_c, gz_w_post in HP2. cbv beta iota in HP2.
        destruct HP2 as (t0' & t1' & t2' & b1 & b2 & b3 & b4 & b5 & b6 & b7 & t3' & t4' & t5' & t6' & F' & fc' & m2 & LBL'
                         & -> & HCP & HBK & HLK & HWH & HKP & _ & HAV & HGP & _).
        cbv beta. cbn [fst snd]. unfold vac_tail. cbv beta iota zeta.
        destruct HKP as (KIN & KOUT).
        destruct (KIN bi si Hin) as (si1 & Hin1 & HLbi).
        pose proof HWH as HWH0.
        destruct HWH as (HM1 & HREP1 & HH1 & HWI1 & HHP1).
        destruct HREP1 as (pa1 & ma1 & ia1 & oa1 & nx1 & st1 & jk1 & hw1 & ef1 & rs1 & fn1 & ni1 & no1 & ao1 & p11 & p21 &
                           z11 & z21 & Hself1 & Hc1 & LQ1 & LQ2 & LQ3 & LQ4 & Hrg1 & Hrest1 & Hbf1 & Hmd1 & Hap1).
        destruct HWI1 as (HWOK1 & H1361).
        assert (HSZ1' : gz_size g1 <> 0).
        { intros E. destruct HWOK1 as ((_ & _ & _ & _ & _ & _ & _ & _ & S0' & _) & _). destruct (S0' E) as (E2 & _).
          rewrite Hin1 in E2. discriminate. }
        destruct Hrest1 as (Hpb1 & Hpc1 & Hmsg1 & Hbuf1 & Hstrm1).
        assert (HBU1 : gz_bufs g1 = true) by (unfold gz_bufs; apply negb_true_iff, Z.eqb_neq; exact HSZ1').
        destruct (Hbuf1 HBU1) as [Hbi1 Hbo1].
        pose proof Hbi1 as Hbi10. unfold buf_ok in Hbi1. rewrite Hin1 in Hbi1.
        destruct Hbi1 as ((ki1 & Hki1 & HAi1 & HNi1) & _ & _ & _).
        rewrite HLbi, Hki in Hki1. injection Hki1 as <-.
        assert (USP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 16)) = bv_unsigned sp - 16)
          by (rewrite unsigned_lit by slia; reflexivity).
        pose proof HCP as HCP0.
        destruct HCP as ((MI2 & ST2 & RX2 & RH2 & LR2 & RP2 & SC2 & EC2 & SR2 & KP2) & XP2 & ND2 & IDS2).
        rewrite USP in ST2, RP2.
        assert (IA1 : 0 <= ia1 < 2^64) by slia.
         
        assert (FR2 : rw_cells psegsUS m2 (bv_unsigned sp - 16) [C8 s0; C8 ra]).
        { refine (DrvAgree.rw_cells_magree psegsUS (fun a => bv_unsigned sp - 16 <= a < bv_unsigned sp) m1 m2 _ _ _ FR1 _).
          - intros a Ha Hpa. apply (RPC (LB ++ LBL) (bv_unsigned sp - 16) _ m1 m2 a RP2 Ha).
            + apply RCA. slia.
            + intros [Hx | Hx].
              * pose proof (vac_gzfp_below st LB LBL m (Lof d LBL) p g a HR (conj HNDb (conj HIN HID)) Hself0 Hx). slia.
              * unfold gz_xsys in Hx. destruct Hx as [Hx | [Hx | Hx]]; [revert HSYS; slia | revert HEA; slia |].
                pose proof (SCB a Hx). slia.
          - intros a Ha. cbn [cells_size csize] in Ha. slia. }
        clear RX2 LR2 SC2 EC2 SR2 KP2 XP2 ND2 IDS2 RP2 HWH0 H1361 Hbo1 HC1 HW1 HPRE1 FR1 MI1 ST1 HC' HW0
              Hpb Hpc Hmsg Hbuf Hstrm Hbo Hbi0 Cin.
         
        destruct HHP1 as (HNDb1 & HIN1 & HID1).
        assert (OWN1 : forall b k, In b (gz_owned g1) -> Lof d' LBL' b = Some k -> 0 <= blk_addr k /\ blk_addr k + blk_size k <= 2^64).
        { intros b k Hb Hk. destruct (HIN1 b ltac:(change (gz_blks g1) with (gz_self g1 :: gz_owned g1); right; exact Hb))
            as (k' & Hk' & HinL'). rewrite Hk in Hk'. injection Hk' as <-.
          destruct (RHB st' (LB ++ LBL') m2 k RH2 ltac:(apply in_or_app; right; exact HinL')) as (A0 & A1 & A2). slia. }
        destruct (Z.eqb_spec (gz_avail_in g1) 0) as [A1 | A1].
        *  
          eapply (vac_avail0_machine ra sp gp tp t0' t1' t2' s0 a0 s1 (Z_to_bv 64 r) b1 b2 b3 b4 b5 b6 b7 s2 s3 s4 s5 s6 s7
                    s8 s9 s10 s11 t3' t4' t5' t6' F' fc' m2 p g1 pa1 ma1 ia1 oa1 nx1 st1 jk1 hw1 ef1 rs1 fn1 ni1 no1 ao1
                    p11 p21 z11 z21 lo);
            [exact Ha0 | exact AP0 | exact AP1 | exact Hc1 | exact LQ1 | exact LQ2 | exact LQ3 | exact LQ4 | exact A1
            | exact IA1 | exact FR2 | exact ST2 | exact LO0 | exact LO16 | exact SPH | exact HSPA | exact PSP | exact MI2 | ].
          intros a1'' a2'' a3'' m3 MU3 WM3 MI3 ST3 HC3. unfold gz_vacate_post. cbv beta iota. unfold gz_w_post. cbv beta iota.
          exists t0', t1', t2', a1'', a2'', a3'', b4, b5, b6, b7, t3', t4', t5', t6', F', fc', m3, LBL'.
          split; [reflexivity|].
          assert (HSTW : forall a, 0 <= a < 2^64 -> ~ gz_state_w p a -> m3 (wa a) = m2 (wa a)).
          { intros a Ha Hn. apply MU3. cbn [outside]. split; [|exact I]. rewrite wa_unsigned by slia.
            unfold gz_state_w in Hn. slia. }
          split.
          { apply (GzDpostSeqP.gz_call_post_seq_wf psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS
                     prelro0S RHH RHB RPX RXH SCF SCB APX RTR RWK SHF GZVACATE_DEPTH_U GZVACATE_TICKS_U m st d LB LBL ra sp
                     (Z_to_bv 64 (bv_unsigned sp - 16)) tp fc fc' lo B m1 m2 m3 (gzfp (Lof d LBL) p g) (gzfp (Lof d LBL) p g) st' d' LBL' HPRE0);
              [rewrite USP; vac_depths; slia | | exact WM1 | exact HCP0 | | exact WM3
              | exact MI3 | | ].
            - intros x Hx _. apply MU1. cbn [outside]. split; [| exact I]. rewrite USP in Hx. exact Hx.
            - intros x Hx HX. apply MU3. cbn [outside]. split; [| exact I]. intros Hw. apply HX. split.
              + left. slia.
              + destruct Hself1 as (ks1 & Hks1 & HAs1 & HNs1). exists ks1. split.
                * apply in_or_app. right. exact (BMI _ _ _ _ Hks1).
                * slia.
            - rewrite USP. exact (proj2 (stk_split psegsUS m3 lo (bv_unsigned sp - 16) (bv_unsigned sp) ST3 ltac:(slia))).
            - intros a Ha. left. exact Ha. }
          split; [exact HBK |]. split; [exact HLK |].
          assert (HWC : gz_whandle_c psegsUS bmapS gz_defrep gz_infrep m3 d' LBL' p (gz_set_next_in (GpBuf 0) g1)).
          { assert (HR3 : gzrest psegsUS gz_defrep gz_infrep m3 (Lof d' LBL') p g1 pa1 ma1 ia1 oa1).
            { apply (GzStateRebuildP.gzrest_munch_fp psegsUS gz_defrep gz_infrep m2 m3 (Lof d' LBL') p g1 pa1 ma1 ia1 oa1
                       FDH FIH (conj Hpb1 (conj Hpc1 (conj Hmsg1 (conj Hbuf1 Hstrm1)))) Hap1 WM3).
              intros a Hr Hn. apply HSTW; [| exact Hn].
              destruct Hr as [Hr | (b & k & Hb & Hk & Hr)]; [slia |]. pose proof (OWN1 b k Hb Hk). slia. }
            assert (EL1 : gz_in_live g1 = (0, 0)) by (unfold gz_in_live; rewrite A1; destruct (gz_next_in g1); reflexivity).
            pose proof (gzc_get136 m3 p g1 pa1 ma1 ia1 oa1 nx1 st1 jk1 hw1 ef1 rs1 fn1 ia1 no1 ao1 p11 p21 z11 z21 HC3) as C3.
            split; [exact HM1 |].
            split.
            { exists pa1, ma1, ia1, oa1, nx1, st1, jk1, hw1, ef1, rs1, fn1, ia1, no1, ao1, p11, p21, z11, z21.
              split; [exact Hself1 |].
              split.
              { replace (gz_cells (gz_set_next_in (GpBuf 0) g1) pa1 ma1 ia1 oa1 nx1 st1 jk1 hw1 ef1 rs1 fn1 ia1 no1 ao1 p11 p21
                           z11 z21)
                  with (gz_cells g1 pa1 ma1 ia1 oa1 nx1 st1 jk1 hw1 ef1 rs1 fn1 ia1 no1 ao1 p11 p21 z11 z21)
                  by (unfold gz_cells; change (gz_avail_in (gz_set_next_in (GpBuf 0) g1)) with (gz_avail_in g1);
                      rewrite A1; reflexivity).
                exact HC3. }
              split; [exact LQ1 |]. split; [exact LQ2 |]. split; [exact LQ3 |]. split; [exact LQ4 |].
              split; [exact Hrg1 |].
              split.
              { destruct HR3 as (R1 & R2 & R3 & R4 & R5).
                split; [exact R1 |]. split; [exact R2 |]. split; [exact R3 |]. split; [| exact R5].
                intros HB2. destruct (R4 HB2) as [Ri Ro]. split; [| exact Ro].
                change (gz_in_live (gz_set_next_in (GpBuf 0) g1))
                  with (if gz_avail_in g1 =? 0 then (0, 0) else (0, 0 + gz_avail_in g1)).
                rewrite A1. cbn [Z.eqb fst snd]. rewrite EL1 in Ri. cbn [fst snd] in Ri. exact Ri. }
              split; [exact Hbf1 |]. split; [exact Hmd1 | exact Hap1]. }
            split; [exact HH1 |].
            split; [| exact (conj HNDb1 (conj HIN1 HID1))].
            split; [exact (vac_wokwc_avail0 g1 HWOK1 A1) |].
            intros _. exists bi, si1, ki. split; [exact Hin1 |]. split; [rewrite HLbi; exact Hki |].
            rewrite A1 in C3. cbn [Z.eqb] in C3.
            change (gz_next_in (gz_set_next_in (GpBuf 0) g1)) with (GpBuf 0). cbn [gz_ptr_val].
            rewrite Z.add_0_r, HAi1. exact C3. }
          split; [exact HWC |].
          split; [split; [exact KIN | exact KOUT] |].
          split; [change (gz_avail_in (gz_set_next_in (GpBuf 0) g1)) with (gz_avail_in g1); rewrite A1; slia |].
          split.
          { intros _. apply (vac_whandle_c_strict m3 d' LBL' p _ HWC). intros _. split.
            - intros a' E. change (gz_next_in (gz_set_next_in (GpBuf 0) g1)) with (GpBuf 0) in E. discriminate E.
            - intros q' _ Hp. change (gz_avail_in (gz_set_next_in (GpBuf 0) g1)) with (gz_avail_in g1) in Hp.
              rewrite A1 in Hp. slia. }
          { intros Hz. exfalso. exact (Hz eq_refl). }
        *  
          assert (HKI' : Lof d' LBL' bi = Some ki) by (rewrite HLbi; exact Hki).
          pose proof HWOK1 as HWOK1c.
          destruct HWOK1c as ((_ & HW2a1 & HW2b1 & _ & _ & _ & _ & _ & _ & HSZ11) & _).
          destruct (HSZ11 HSZ1') as (HSW1 & (bi1' & bs1 & Hin1' & Hlen1 & Hbl1) & HNI1 & _ & _).
          rewrite Hin1 in Hin1'. injection Hin1' as <- <-.
           
          destruct (HGP q HNX HSZ) as (q1 & HNX1).
          assert (Q1B : 0 <= q1 /\ 0 < gz_avail_in g1 /\ q1 + gz_avail_in g1 <= 2 * gz_want g1).
          { destruct HNI1 as [(a' & E) | [(A0' & _) | (q' & E & Q1 & AV & QA)]].
            - exfalso. congruence.
            - exfalso. exact (A1 A0').
            - assert (q' = q1) by congruence. subst q'. slia. }
          destruct Q1B as (Q10 & AV1 & QA1).
          unfold GzWrite_m.zlen in Hlen1.
          assert (EL1 : gz_in_live g1 = (q1, q1 + gz_avail_in g1)).
          { unfold gz_in_live. rewrite HNX1. destruct (Z.eqb_spec (gz_avail_in g1) 0); [contradiction | reflexivity]. }
          pose proof Hbi10 as Cin1. rewrite EL1 in Cin1. cbn [fst snd] in Cin1. unfold buf_ok in Cin1. rewrite Hin1 in Cin1.
          destruct Cin1 as (_ & HLH1 & HHS1 & j11 & j21 & Cin1).
          pose proof Cin1 as Cw. destruct Cw as [[Cwf _] _]. cbn [cells_wf cell_wf] in Cwf. destruct Cwf as (CW1 & CW2 & CW3 & _).
          set (bsI := j11 ++ zbytes (gz_slice si1 q1 (q1 + gz_avail_in g1)) ++ j21).
          assert (LBS : length bsI = length si1).
          { unfold bsI. rewrite !length_app, CW1, CW2, CW3. slia. }
          assert (ARR2 : u8arr psegsUS m2 ia1 bsI) by exact (vac_rw3_u8arr m2 ia1 _ _ _ _ _ _ Cin1).
          assert (HBS : bi <> gz_self g).
          { intros E. pose proof (Hap bi ki (in_owned_in g bi si Hin) Hki) as HAP.
            pose proof Hki as Hk2. rewrite E, Hks in Hk2. injection Hk2 as <-. revert HAP; slia. }
          assert (AV1B : 0 < gz_avail_in g1 < 2^31) by slia.
          assert (SZ1B : 0 <= gz_size g1 < 2^31) by slia.
          assert (NV1 : 0 <= gz_ptr_val ia1 (gz_next_in g1) < 2^64) by (rewrite HNX1; cbn [gz_ptr_val]; slia).
          eapply evt_cut; [| intros ms' H'; exact H'].
          eapply (vac_to_memmove_machine ra sp gp tp t0' t1' t2' s0 a0 s1 (Z_to_bv 64 r) b1 b2 b3 b4 b5 b6 b7 s2 s3 s4 s5 s6
                    s7 s8 s9 s10 s11 t3' t4' t5' t6' F' fc' m2 p g1 pa1 ma1 ia1 oa1 nx1 st1 jk1 hw1 ef1 rs1 fn1 ni1 no1 ao1
                    p11 p21 z11 z21 lo);
            [exact Ha0 | exact AP0 | exact AP1 | exact Hc1 | exact LQ1 | exact LQ2 | exact LQ3 | exact LQ4 | exact AV1B
            | exact IA1 | exact NV1 | exact FR2 | exact ST2 | exact LO0 | exact LO16 | exact SPH | exact MI2 | ].
          intros e0 e1 e2 e3 HA0 HA1 HA2.
          rewrite HNX1 in HA1. cbn [gz_ptr_val] in HA1.
          assert (E0 : e0 = Z_to_bv 64 ia1) by (apply bv_eq; rewrite unsigned_lit by slia; exact HA0).
          assert (E1 : e1 = Z_to_bv 64 (ia1 + q1)) by (apply bv_eq; rewrite unsigned_lit by slia; exact HA1).
          assert (E2 : e2 = Z_to_bv 64 (gz_avail_in g1)) by (apply bv_eq; rewrite unsigned_lit by slia; exact HA2).
          assert (MM1 : 0 <= ia1) by slia.
          assert (MM2 : ia1 + Z.of_nat (length bsI) <= 2^47) by slia.
          assert (MM3 : ia1 <= ia1) by slia.
          assert (MM4 : ia1 + gz_avail_in g1 <= ia1 + Z.of_nat (length bsI)) by slia.
          assert (MM5 : ia1 <= ia1 + q1) by slia.
          assert (MM6 : ia1 + q1 + gz_avail_in g1 <= ia1 + Z.of_nat (length bsI)) by slia.
          assert (MM7 : 0 <= gz_avail_in g1) by slia.
          eapply evt_cut.
          { apply (MMV (Z_to_bv 64 (AddrUS.f_gz_vacate + 0x78)) (Z_to_bv 64 (bv_unsigned sp - 16)) gp tp t0' t1' t2' a0 s1
                     e0 e1 e2 e3 b4 b5 b6 b7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6' F' fc' m2 ia1 ia1 (ia1 + q1)
                     (gz_avail_in g1) bsI E0 E1 E2 ARR2 MI2 MM1 MM2 MM3 MM4 MM5 MM6 MM7). }
          intros ms3 HMV. unfold F_memmoveS.memmove_postS in HMV.
          destruct HMV as (u0 & u1 & u2 & w1 & w2 & w3 & w4 & w5 & w6 & w7 & u3 & u4 & u5 & u6 & m3 & -> & MU4 & WM4 & MI3
                           & ARR3).
          replace (Z.to_nat (ia1 - ia1)) with 0%nat in ARR3 by slia.
          replace (Z.to_nat (ia1 + q1 - ia1)) with (Z.to_nat q1) in ARR3 by slia.
          assert (HC3 : rw_cells psegsUS m3 p (gz_cells g1 pa1 ma1 ia1 oa1 nx1 st1 jk1 hw1 ef1 rs1 fn1 ni1 no1 ao1 p11 p21 z11 z21)).
          { apply (rw_cells_agree psegsUS m2 m3 p _ Hc1 WM4). intros a Ha. cbn [gz_cells cells_size csize c4 c8] in Ha.
            pose proof (Hap1 bi ki (in_owned_in g1 bi si1 Hin1) HKI') as AP.
            apply MU4. cbn [outside]. split; [| exact I]. rewrite wa_unsigned by slia. revert AP; slia. }
          assert (FR3 : rw_cells psegsUS m3 (bv_unsigned sp - 16) [C8 s0; C8 ra]).
          { apply (rw_cells_agree psegsUS m2 m3 _ _ FR2 WM4). intros a Ha. cbn [cells_size csize] in Ha.
            apply MU4. cbn [outside]. split; [| exact I]. rewrite wa_unsigned by slia. slia. }
          assert (ST3 : stk psegsUS m3 lo (bv_unsigned sp - 16)).
          { apply (stk_transport_disjoint psegsUS [(ia1, ia1 + gz_avail_in g1)] m2 m3 lo (bv_unsigned sp - 16) ST2 MU4 WM4).
            cbn [disjoint_from]. split; [slia | exact I]. }
          eapply (vac_after_memmove_machine ra sp gp tp u0 u1 u2 s0 a0 s1 e0 w1 w2 w3 w4 w5 w6 w7 s2 s3 s4 s5 s6 s7 s8 s9
                    s10 s11 u3 u4 u5 u6 F' fc' m3 p g1 pa1 ma1 ia1 oa1 nx1 st1 jk1 hw1 ef1 rs1 fn1 ni1 no1 ao1 p11 p21 z11 z21 lo);
            [exact Ha0 | exact AP0 | exact AP1 | exact HC3 | exact LQ1 | exact LQ2 | exact LQ3 | exact LQ4 | exact AV1B
            | exact SZ1B | exact IA1 | exact NV1 | exact FR3 | exact ST3 | exact LO0 | exact LO16 | exact SPH | exact PSP
            | exact MI3 | ].
          intros a0'' a1'' a2'' m4 HA0' MU5 WM5 MI4 ST4 HC4. unfold gz_vacate_post. cbv beta iota. unfold gz_w_post. cbv beta iota.
          assert (EA : a0'' = Z_to_bv 64 (if gz_size g1 <? gz_avail_in g1 then 1 else 0)).
          { apply bv_eq. rewrite unsigned_lit by (destruct (gz_size g1 <? gz_avail_in g1); slia). exact HA0'. }
          subst a0''.
          exists u0, u1, u2, a1'', a2'', w3, w4, w5, w6, w7, u3, u4, u5, u6, F', fc', m4, LBL'.
          split; [reflexivity |].
          unfold gzv_set_inb, gzv_inb. rewrite Hin1, HNX1. cbv beta iota.
          set (moved := firstn (Z.to_nat (gz_avail_in g1)) (skipn (Z.to_nat q1) si1)).
          set (s' := moved ++ skipn (length moved) si1).
          assert (LM : length moved = Z.to_nat (gz_avail_in g1)).
          { unfold moved. rewrite length_firstn, length_skipn. slia. }
          assert (LS' : length s' = length si1).
          { unfold s'. rewrite length_app, length_skipn, LM. slia. }
          assert (MU45 : forall a, 0 <= a < 2^64 -> ~ (p + 136 <= a < p + 144) -> ~ (ia1 <= a < ia1 + gz_avail_in g1) ->
                         m4 (wa a) = m2 (wa a)).
          { intros a Ha N1 N2. rewrite MU5; [| cbn [outside]; split; [| exact I]; rewrite wa_unsigned by slia; exact N1].
            apply MU4. cbn [outside]. split; [| exact I]. rewrite wa_unsigned by slia. exact N2. }
          split.
          { apply (GzDpostSeqP.gz_call_post_seq_wf psegsUS AddrUS.d_fabsent RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS
                     prelro0S RHH RHB RPX RXH SCF SCB APX RTR RWK SHF GZVACATE_DEPTH_U GZVACATE_TICKS_U m st d LB LBL ra sp
                     (Z_to_bv 64 (bv_unsigned sp - 16)) tp fc fc' lo B m1 m2 m4 (gzfp (Lof d LBL) p g) (gzfp (Lof d LBL) p g)
                     st' d' LBL' HPRE0);
              [rewrite USP; vac_depths; slia | | exact WM1 | exact HCP0 | |
               exact (wmono_trans psegsUS _ _ _ WM4 WM5) | exact MI4 | | ].
            - intros x Hx _. apply MU1. cbn [outside]. split; [| exact I]. rewrite USP in Hx. exact Hx.
            - intros x Hx HX. rewrite MU5.
              + apply MU4. cbn [outside]. split; [| exact I]. intros Hw. apply HX. split.
                * right. exists bi, ki.
                  split; [change (gz_blks g) with (gz_self g :: gz_owned g); right; exact (in_owned_in g bi si Hin) |].
                  split; [exact HBS |]. split; [exact Hki | slia].
                * exists ki. split; [apply in_or_app; right; exact (BMI _ _ _ _ HKI') | slia].
              + cbn [outside]. split; [| exact I]. intros Hw. apply HX. split.
                * left. slia.
                * destruct Hself1 as (ks1 & Hks1 & HAs1 & HNs1). exists ks1.
                  split; [apply in_or_app; right; exact (BMI _ _ _ _ Hks1) | slia].
            - rewrite USP. exact (proj2 (stk_split psegsUS m4 lo (bv_unsigned sp - 16) (bv_unsigned sp) ST4 ltac:(slia))).
            - intros a Ha. left. exact Ha. }
          split; [exact HBK |]. split; [exact HLK |].
          assert (EB : gz_blks (gz_set_next_in (GpBuf 0) (gz_set_in (Some (bi, s')) g1)) = gz_blks g1).
          { change (gz_blks (gz_set_next_in (GpBuf 0) (gz_set_in (Some (bi, s')) g1)))
              with ([gz_self g1; gz_path_blk g1] ++ [bi] ++ (match gz_out g1 with Some (b, _) => [b] | None => [] end)
                    ++ (match gz_msg g1 with GzMsg b _ => [b] | GzNoMsg => [] end) ++ gz_strm_blks (gz_strm g1)).
            unfold gz_blks. rewrite Hin1. reflexivity. }
          assert (BLS' : GzWrite_m.byte_list s').
          { unfold GzWrite_m.byte_list, s', moved. apply Forall_app. split.
            - apply vac_forall_firstn. apply vac_forall_skipn. exact Hbl1.
            - apply vac_forall_skipn. exact Hbl1. }
          assert (HWC : gz_whandle_c psegsUS bmapS gz_defrep gz_infrep m4 d' LBL' p
                          (gz_set_next_in (GpBuf 0) (gz_set_in (Some (bi, s')) g1))).
          { split; [exact HM1 |].
            split.
            { exists pa1, ma1, ia1, oa1, nx1, st1, jk1, hw1, ef1, rs1, fn1, ni1, no1, ao1, p11, p21, z11, z21.
              split; [exact Hself1 |].
              split; [exact HC4 |].
              split; [exact LQ1 |]. split; [exact LQ2 |]. split; [exact LQ3 |]. split; [exact LQ4 |].
              split; [exact (vac_ranges_newin g1 bi s' Hrg1 BLS') |].
              split.
              { apply (vac_gzrest_newin m2 m4 (Lof d' LBL') p g1 _ pa1 ma1 ia1 oa1 bi si1
                         (conj Hpb1 (conj Hpc1 (conj Hmsg1 (conj Hbuf1 Hstrm1)))) HNDb1 (wmono_trans psegsUS _ _ _ WM4 WM5) Hin1);
                  [ | | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity
                  | reflexivity | ].
                - intros a Hz. unfold gz_zs_kept in Hz.
                  pose proof (Hap1 bi ki (in_owned_in g1 bi si1 Hin1) HKI') as AP.
                  apply MU45.
                  + revert Hz; slia.
                  + revert Hz; slia.
                  + revert AP Hz; slia.
                - intros bq kq a Hbq Hne Hkq Hr. pose proof (OWN1 bq kq Hbq Hkq) as [O0 O1].
                  pose proof (Hap1 bq kq Hbq Hkq) as AP2.
                  assert (DJ : blk_addr kq + blk_size kq <= blk_addr ki \/ blk_addr ki + blk_size ki <= blk_addr kq).
                  { assert (IB2 : In bq (gz_blks g1)) by (change (gz_blks g1) with (gz_self g1 :: gz_owned g1); right; exact Hbq).
                    assert (IBI : In bi (gz_blks g1))
                      by (change (gz_blks g1) with (gz_self g1 :: gz_owned g1); right; exact (in_owned_in g1 bi si1 Hin1)).
                    destruct (HIN1 bq IB2) as (kq' & Hkq' & Hin2). rewrite Hkq in Hkq'. injection Hkq' as <-.
                    destruct (HIN1 bi IBI) as (ki' & Hki' & Hini). rewrite HKI' in Hki'. injection Hki' as <-.
                    apply (RHD st' (LB ++ LBL') m2 kq ki RH2 (in_or_app _ _ _ (or_intror Hin2)) (in_or_app _ _ _ (or_intror Hini))).
                    intros Eid. apply Hne. exact (HID1 bq bi kq ki IB2 IBI Hkq HKI' Eid). }
                  apply MU45.
                  + slia.
                  + revert AP2; slia.
                  + revert DJ; slia.
                - intros _.
                  change (gz_in (gz_set_next_in (GpBuf 0) (gz_set_in (Some (bi, s')) g1))) with (Some (bi, s')).
                  change (gz_in_live (gz_set_next_in (GpBuf 0) (gz_set_in (Some (bi, s')) g1)))
                    with (if gz_avail_in g1 =? 0 then (0, 0) else (0, 0 + gz_avail_in g1)).
                  replace (gz_avail_in g1 =? 0) with false by (symmetry; apply Z.eqb_neq; exact A1).
                  cbn [fst snd]. rewrite Z.add_0_l.
                  split; [exists ki; split; [exact HKI' | split; [exact HAi1 | rewrite LS'; exact HNi1]] |].
                  split; [slia |]. split; [rewrite LS'; slia |].
                  exists [], (skipn (Z.to_nat (gz_avail_in g1)) bsI).
                  assert (EX : zbytes (gz_slice s' 0 (gz_avail_in g1)) = zbytes (gz_slice si1 q1 (q1 + gz_avail_in g1))).
                  { f_equal. unfold gz_slice, s'. rewrite Z.sub_0_r. change (Z.to_nat 0) with 0%nat. cbn [skipn].
                    rewrite firstn_app, LM, Nat.sub_diag. cbn [firstn]. rewrite app_nil_r, firstn_all2 by slia.
                    unfold moved. f_equal. f_equal. slia. }
                  assert (EBS : MoveBytesS.move_bytes bsI 0 (Z.to_nat q1) (Z.to_nat (gz_avail_in g1))
                                = zbytes (gz_slice si1 q1 (q1 + gz_avail_in g1)) ++ skipn (Z.to_nat (gz_avail_in g1)) bsI).
                  { unfold bsI. apply vac_move_split; [exact CW1 | rewrite CW2; f_equal; slia]. }
                  rewrite EBS, <- EX in ARR3.
                  refine (rw_cells_agree psegsUS m3 m4 ia1 _ _ WM5 _).
                  + apply (vac_u8arr_rw3 m3 ia1 _ _ _ _ _ _ _ ARR3); [reflexivity | reflexivity | |].
                    * unfold zbytes, gz_slice. rewrite length_map, length_firstn, length_skipn, LS'. slia.
                    * rewrite length_skipn, LBS, LS'. reflexivity.
                  + intros a Ha. cbn [cells_size csize] in Ha.
                    pose proof (Hap1 bi ki (in_owned_in g1 bi si1 Hin1) HKI') as AP.
                    apply MU5. cbn [outside]. split; [| exact I]. rewrite wa_unsigned by slia. revert AP; slia. }
              split; [intros E; exfalso; unfold gz_bufs in E; apply negb_false_iff, Z.eqb_eq in E; exact (HSZ1' E) |].
              split; [exact Hmd1 |].
              unfold gz_apart, gz_owned. rewrite EB. exact Hap1. }
            split; [exact HH1 |].
            split.
            { split; [exact (vac_wokwc_move g1 bi si1 q1 s' HWOK1 HSZ1' Hin1 HNX1 ltac:(slia) Q10 QA1 LS' BLS') |].
              intros _. exists bi, s', ki. split; [reflexivity |]. split; [exact HKI' |].
              pose proof (gzc_get136 m4 p _ pa1 ma1 ia1 oa1 nx1 st1 jk1 hw1 ef1 rs1 fn1 ni1 no1 ao1 p11 p21 z11 z21 HC4) as C4.
              replace (gz_avail_in (gz_set_next_in (GpBuf 0) g1) =? 0) with false in C4
                by (symmetry; apply Z.eqb_neq; exact A1).
              change (gz_next_in (gz_set_next_in (GpBuf 0) g1)) with (GpBuf 0) in C4.
              change (gz_next_in (gz_set_next_in (GpBuf 0) (gz_set_in (Some (bi, s')) g1))) with (GpBuf 0).
              cbn [gz_ptr_val] in C4 |- *. rewrite HAi1. exact C4. }
            unfold gz_in_heap. rewrite EB. exact (conj HNDb1 (conj HIN1 HID1)). }
          split; [exact HWC |].
          split.
          { split.
            { intros bx sx Hbx. rewrite Hin in Hbx. injection Hbx as <- <-. exists s'. split; [reflexivity | exact HLbi]. }
            { exact KOUT. } }
          split; [exact HAV |].
          split.
          {  
            destruct (Z.ltb_spec (gz_size g1) (gz_avail_in g1)) as [L | L]; intros Hv.
            - exfalso. cbv beta iota in Hv. discriminate Hv.
            - apply (vac_whandle_c_strict m4 d' LBL' p _ HWC). intros _. split.
              + intros a' E. change (gz_next_in (gz_set_next_in (GpBuf 0) (gz_set_in (Some (bi, s')) g1))) with (GpBuf 0) in E.
                discriminate E.
              + intros q' E _. change (gz_next_in (gz_set_next_in (GpBuf 0) (gz_set_in (Some (bi, s')) g1))) with (GpBuf 0) in E.
                injection E as <-.
                change (gz_avail_in (gz_set_next_in (GpBuf 0) (gz_set_in (Some (bi, s')) g1))) with (gz_avail_in g1).
                change (gz_size (gz_set_next_in (GpBuf 0) (gz_set_in (Some (bi, s')) g1))) with (gz_size g1). slia. }
          {  
            destruct (Z.ltb_spec (gz_size g1) (gz_avail_in g1)) as [L | L]; intros Hv.
            - split; [reflexivity |]. split; [reflexivity | exact L].
            - exfalso. exact (Hv eq_refl). }
    -  
      destruct (HNULL a ltac:(first [exact HNX | reflexivity])) as [-> A0].
      apply EARLY.
      + apply (vac_whandle_c_strict m d LBL p g HW0). intros _. split.
        * intros a' E. split; [congruence | exact A0].
        * intros q' E _. exfalso. congruence.
      + cbv zeta. left. rewrite A0. reflexivity.
  Qed.
End VacPf.
