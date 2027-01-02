(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRdOpsM GzRdOpsMF.
Import ListNotations.
Open Scope Z_scope.

 
Lemma rdk_cb1_c1 : forall segs m A b, rw_cells segs m A [CB 1 [b]] -> rw_cells segs m A [C1 b].
Proof. intros segs m A b [[_ HB] HW]. split; [split; [cbn; tauto| exact HB]| exact HW]. Qed.

 
Lemma rdk_live_byte : forall segs m L bo oo a nx hv,
  GzStateP.buf_ok segs m L (Some (bo, oo)) a nx (nx + hv) -> 0 < hv ->
  rw_cells segs m (a + nx) [C1 (Z_to_bv 8 (nth (Z.to_nat nx) oo 0))].
Proof.
  intros segs m L bo oo a nx hv (_ & (H0 & H1) & H2 & j1 & j2 & C) Hh.
  pose proof (proj1 (rw_cells_app segs m a [CB (Z.to_nat nx) j1] _) C) as [_ C1].
  cbn [cells_size csize] in C1. rewrite Nat.add_0_r, Z2Nat.id in C1 by lia.
  pose proof (proj1 (rw_cells_app segs m (a + nx) [CB (Z.to_nat (nx + hv - nx))
                (GzStateP.zbytes (gz_slice oo nx (nx + hv)))] _) C1) as [C2 _].
  assert (EN : Z.to_nat (nx + hv - nx) = S (Z.to_nat hv - 1)) by lia.
  rewrite EN in C2.
  pose proof (rw_cells_split_CB segs m (a + nx) [] _ _ [] [1; Z.to_nat hv - 1]%nat C2 ltac:(cbn; lia)) as C3.
  cbn [app mk_CB_cells] in C3.
  pose proof (proj1 (rw_cells_app segs m (a + nx) [CB 1 (firstn 1 (GzStateP.zbytes (gz_slice oo nx (nx + hv))))] _) C3)
    as [C4 _].
  apply rdk_cb1_c1.
  assert (LS : (Z.to_nat nx < length oo)%nat) by lia.
  unfold GzStateP.zbytes, gz_slice in C4. rewrite EN in C4.
  destruct (skipn (Z.to_nat nx) oo) as [|x r] eqn:ES.
  { pose proof (skipn_length (Z.to_nat nx) oo) as SL. rewrite ES in SL. cbn in SL. lia. }
  assert (EX : nth (Z.to_nat nx) oo 0 = x).
  { rewrite <- (firstn_skipn (Z.to_nat nx) oo) at 1. rewrite ES.
    rewrite app_nth2 by (rewrite firstn_length_le by lia; lia).
    rewrite firstn_length_le by lia. rewrite Nat.sub_diag. reflexivity. }
  rewrite EX. cbn [firstn map] in C4. exact C4.
Qed.

 
Lemma rdk_eqb_s32 : forall e c, -2^31 <= e < 2^31 -> -2^31 <= c < 2^31 -> e <> c ->
  bv_eqb (sx32 (Z_to_bv 64 e)) (Z_to_bv 64 c) = false.
Proof.
  intros e c He Hc Hne. rewrite (sx32_small e He), bv_eqb_Z, !unsigned_lit_wrap.
  unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with 18446744073709551616.
  apply Z.eqb_neq. intros E. Z.div_mod_to_equations. lia.
Qed.

 
Lemma rdk_eqb0_false : forall a : word, 0 < bv_unsigned a -> bv_eqb a (Z_to_bv 64 0) = false.
Proof.
  intros a Ha. rewrite bv_eqb_Z, unsigned_lit_wrap. unfold bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 64) with 18446744073709551616. rewrite Z.mod_0_l by lia. apply Z.eqb_neq. lia.
Qed.

 
Lemma rdk_word_of_unsigned : forall (a : word) p, bv_unsigned a = p -> a = Z_to_bv 64 p.
Proof. intros a p H. rewrite <- H. symmetry. apply Z_to_bv_bv_unsigned. Qed.
Lemma rdk_word_range : forall (a : word) p, bv_unsigned a = p -> 0 <= p < 2 ^ 64.
Proof. intros a p H. rewrite <- H. pose proof (bv_unsigned_in_range _ a) as R. unfold bv_modulus in R. exact R. Qed.

Lemma rdk_ranges_err : forall g, gz_ranges g -> -2^31 <= gz_err g < 2^31.
Proof. intros g H. unfold gz_ranges, gz_s32 in H. tauto. Qed.

 
Lemma rdk_serious_ne : forall g, GzReadM.gz_serious g = true -> gz_err g <> 0 /\ gz_err g <> -5.
Proof.
  intros g H. unfold GzReadM.gz_serious, ZIface.Z_OK, ZIface.Z_BUF_ERROR in H.
  destruct (Z.eqb_spec (gz_err g) 0); destruct (Z.eqb_spec (gz_err g) (-5)); cbn in H; try discriminate. lia.
Qed.
Lemma rdk_serious_of : forall g, gz_err g <> 0 -> gz_err g <> -5 -> GzReadM.gz_serious g = true.
Proof.
  intros g N0 N5. unfold GzReadM.gz_serious, ZIface.Z_OK, ZIface.Z_BUF_ERROR.
  destruct (Z.eqb_spec (gz_err g) 0); [contradiction|]. destruct (Z.eqb_spec (gz_err g) (-5)); [contradiction|].
  reflexivity.
Qed.

 
Ltac rdk_brc :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      let H := fresh "C" in
      first [assert (H : c = true) by (vm_compute; reflexivity) | assert (H : c = false) by (vm_compute; reflexivity)];
      rewrite H; cbv iota; clear H
  end.
 
Ltac rdk_brboth K :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:K
  end.



Definition RDK_GROUPS : list nat := [1; 2; 1; 1; 7; 1; 1; 1; 1; 1; 1; 4; 1; 1; 1; 1; 1; 1; 4]%nat.
 
Ltac rdk_split_groups H ns0 :=
  let ns := eval cbv delta [RDK_GROUPS] in ns0 in
  lazymatch ns with
  | (?n :: ?r)%list =>
      lazymatch r with
      | nil => idtac
      | _ =>
          lazymatch type of H with
          | rw_cells ?segs ?m ?A ?cs =>
              let K := fresh "K" in let R := fresh "R" in
              change cs with (firstn n cs ++ skipn n cs) in H;
              destruct (proj1 (rw_cells_app segs m A (firstn n cs) (skipn n cs)) H) as [K R]; clear H;
              cbn [firstn skipn] in K, R;
              cbn [cells_size csize Nat.add] in R;
              repeat match type of R with context [Z.of_nat ?k] =>
                let v := eval vm_compute in (Z.of_nat k) in change (Z.of_nat k) with v in R end;
              repeat match type of R with context [Z.add (Z.add ?B ?x) ?y] =>
                is_Zlit x; is_Zlit y; let v := eval vm_compute in (x + y)%Z in
                replace (Z.add (Z.add B x) y) with (Z.add B v) in R by lia end;
              rdk_split_groups R r
          end
      end
  end.
 
Ltac rdk_join_one :=
  lazymatch goal with
  | |- rw_cells ?segs ?m ?A ?cs =>
      first [ match goal with K : rw_cells segs m ?A' ?cs' |- _ =>
                unify cs cs'; apply (rwc_at segs m A' A cs); [lia| exact K] end
            | fail 1 ]
  end.
Ltac rdk_join_groups ns0 :=
  let ns := eval cbv delta [RDK_GROUPS] in ns0 in
  lazymatch ns with
  | (?n :: ?r)%list =>
      lazymatch r with
      | nil => rdk_join_one
      | _ =>
          lazymatch goal with
          | |- rw_cells ?segs ?m ?A ?cs =>
              change cs with (firstn n cs ++ skipn n cs);
              apply (proj2 (rw_cells_app segs m A (firstn n cs) (skipn n cs))); cbn [firstn skipn]; split;
              [ rdk_join_one
              | cbn [cells_size csize Nat.add];
                repeat match goal with |- context [Z.of_nat ?k] =>
                  let v := eval vm_compute in (Z.of_nat k) in change (Z.of_nat k) with v end;
                rdk_join_groups r ]
          end
      end
  end.



Lemma rdk_rep_take1 : forall segs dr ir (m m' : word -> option byte) L p g pa ma ia oa nx st jk hw ef rs fn ni no ao
    pad1 pad2 zr1 zr2,
  GzStateP.GZ_DEFREP_HEAP_FRAME segs dr -> GzStateP.GZ_INFREP_HEAP_FRAME segs ir ->
  GzStateP.blk_is L (gz_self g) p 248 ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  gz_ranges g -> GzStateP.gzrest segs dr ir m L p g pa ma ia oa ->
  (GzStateP.gz_bufs g = false -> gz_in g = None /\ gz_out g = None) ->
  (gz_mode g = GZ_READ \/ gz_mode g = GZ_WRITE) -> GzStateP.gz_apart L g p ->
  gz_mode g = GZ_READ -> 0 < gz_have g ->
  Frame.wmono segs m m' ->
  (forall a, (p <= a < p + 248 \/ GzStateP.gz_blks_fp L (GzStateP.gz_owned g) a) -> ~ GzStateP.gz_state_w p a ->
     m' (wa a) = m (wa a)) ->
  rw_cells segs m' p [C4 (Z_to_bv 64 (gz_have g - 1))] ->
  rw_cells segs m' (p + 4) [CB 4 pad1; C8 (Z_to_bv 64 (oa + gz_next g + 1))] ->
  rw_cells segs m' (p + 16) [C8 (Z_to_bv 64 (gz_pos g + 1))] ->
  rw_cells segs m' (p + 24) (skipn 4 (GzStateP.gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)) ->
  GzStateP.gzrep segs dr ir m' L p (GzRdOpsM.gz_take1 g).
Proof.
  intros until zr2. intros FDH FIH Hs L1 L2 L3 L4 Hr Hrest Hb Hm Hap Hmode Hh WM AG C0 C4 C16 C24.
  pose proof (GzRdOpsMF.take1_pos g Hr Hh) as EP.
  exists pa, ma, ia, oa, (oa + gz_next g + 1), st, jk, hw, ef, rs, fn, ni, no, ao, pad1, pad2, zr1, zr2.
  split; [exact Hs|].
  split.
  { unfold GzStateP.gz_cells, GzStateP.c4, GzStateP.c8.
    assert (EX : (if GzStateP.gz_next_live (GzRdOpsM.gz_take1 g) then oa + gz_next (GzRdOpsM.gz_take1 g)
                  else oa + gz_next g + 1) = oa + gz_next g + 1).
    { change (gz_next (GzRdOpsM.gz_take1 g)) with (gz_next g + 1).
      destruct (GzStateP.gz_next_live (GzRdOpsM.gz_take1 g)); lia. }
    rewrite EX, EP.
    rdk_join_groups [1; 2; 1; 28]%nat. }
  split; [exact L1|]. split; [exact L2|]. split; [exact L3|]. split; [exact L4|].
  split; [exact (GzRdOpsMF.take1_ranges g Hr Hh)|].
  split.
  { apply (GzStateP.gzrest_rewin_out segs dr ir m' L p g (GzRdOpsM.gz_take1 g) pa ma ia oa);
      [ exact (GzStateP.gzrest_munch segs dr ir m m' L p g pa ma ia oa FDH FIH Hrest Hap WM AG)
      | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity
      | reflexivity | ].
    unfold GzStateP.gz_win_in, gz_out_live.
    change (gz_mode (GzRdOpsM.gz_take1 g)) with (gz_mode g).
    change (gz_have (GzRdOpsM.gz_take1 g)) with (gz_have g - 1).
    change (gz_next (GzRdOpsM.gz_take1 g)) with (gz_next g + 1).
    rewrite Hmode, Z.eqb_refl.
    destruct (Z.ltb_spec 0 (gz_have g)); [|lia].
    destruct (Z.ltb_spec 0 (gz_have g - 1)); [right; cbn [fst snd]; lia| left; reflexivity]. }
  split; [exact Hb|]. split; [exact Hm|]. exact Hap.
Qed.
